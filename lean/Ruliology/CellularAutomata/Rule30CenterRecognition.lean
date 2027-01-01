module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Recognizing Rule 30 from the center column

A single black cell on white, with the entire infinite background evolved.
The observer sees only the center, and the rule number is in [0,256).
Two samples are sufficient and one cannot suffice. The shortest initial
segment that suffices runs through time six. Both criteria determine the
whole center stream, up to the inevitable reflection of the rule.

The proofs evaluate a finite certificate using bitwise operations on
natural numbers. A shrinking interval invariant connects each observed
bit to the infinite automaton, even for a nonquiescent white background.
The two samples also determine the entire diagram up to one reflection,
so Jen's uniqueness theorem applies to the unknown rule.

The numbering and evolution follow Rule30Equivalents.Symmetry. We use
core Lean to stay independent of the Mathlib-based equivalences library.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CenterRecognition

def ruleBit (r : Nat) (l c b : Bool) : Bool :=
  r.testBit (4 * l.toNat + 2 * c.toNat + b.toNat)

def evolve (r : Nat) (seed : Int → Bool) : Nat → Int → Bool
  | 0, x => seed x
  | t + 1, x => ruleBit r (evolve r seed t (x - 1)) (evolve r seed t x)
      (evolve r seed t (x + 1))

def blackSeed (x : Int) : Bool := decide (x = 0)

def center (r t : Nat) := evolve r blackSeed t 0

theorem mirror (t : Nat) (x : Int) :
    evolve 86 blackSeed t x = evolve 30 blackSeed t (-x) := by
  induction t generalizing x with
  | zero => simp [evolve, blackSeed]
  | succ t ih =>
    have swap (l c b : Bool) : ruleBit 86 l c b = ruleBit 30 b c l := by
      cases l <;> cases c <;> cases b <;> decide
    simp only [evolve, ih, swap, show -(x-1) = -x+1 by omega, show -(x+1) = -x-1 by omega]

theorem mirror_center (t : Nat) : center 86 t = center 30 t := by
  simpa only [center, Int.neg_zero] using mirror t 0

/-! ## A packed evaluator with a shrinking interval of valid bits

At time t, bit i stands for site i+t-26. Its initial dependency interval
is [i,i+2t] in the packed coordinates. No padding is observed.
-/
private def mux (x a b : Nat) := a ^^^ (x &&& (a ^^^ b))
private def leaf (r j : Nat) := if r.testBit j then 2^53 - 1 else 0
private def pair (r j b : Nat) := mux b (leaf r j) (leaf r (j+1))
private def half (r j c b : Nat) := mux c (pair r j b) (pair r (j+2) b)
private def tick (r w : Nat) :=
  mux w (half r 0 (w >>> 1) (w >>> 2)) (half r 4 (w >>> 1) (w >>> 2))
private def packed (r : Nat) : Nat → Nat
  | 0 => 2^26
  | t+1 => tick r (packed r t)

private theorem mux_bit (x a b i : Nat) :
    (mux x a b).testBit i = if x.testBit i then b.testBit i else a.testBit i := by
  simp only [mux, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

private theorem leaf_bit (r j i : Nat) (h : i < 53) :
    (leaf r j).testBit i = r.testBit j := by
  simp only [leaf]
  cases r.testBit j
  · simp
  · exact (Nat.testBit_two_pow_sub_one 53 i).trans (decide_eq_true h)

private theorem tick_bit (r w i : Nat) (h : i < 53) :
    (tick r w).testBit i =
      ruleBit r (w.testBit i) (w.testBit (1+i)) (w.testBit (2+i)) := by
  simp only [tick, half, pair, mux_bit, leaf_bit _ _ i h, Nat.testBit_shiftRight]
  cases w.testBit i <;> cases w.testBit (1+i) <;> cases w.testBit (2+i) <;> rfl

private theorem correct (r t i : Nat) (h : i + 2*t < 53) :
    (packed r t).testBit i = evolve r blackSeed t ((i : Int) + t - 26) := by
  induction t generalizing i with
  | zero =>
    rw [packed, Nat.testBit_two_pow, evolve, blackSeed]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  | succ t ih =>
    rw [packed, tick_bit _ _ _ (by omega), evolve,
      ih i (by omega), ih (1+i) (by omega), ih (2+i) (by omega)]
    congr 2 <;> omega

private def readCenter (r t : Nat) := (packed r t).testBit (26-t)

private theorem read_eq (r t : Nat) (h : t ≤ 26) :
    readCenter r t = center r t := by
  rw [readCenter, correct _ _ _ (by omega), center]
  congr 1
  omega

/-! ## The exact survivors -/
private def sparse (r : Nat) := !(readCenter r 20) && readCenter r 26

private def early (r : Nat) :=
  readCenter r 3 && readCenter r 4 && readCenter r 5 && !(readCenter r 6)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem two_reads : (List.range 256).filter sparse = [30, 86] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem four_reads : (List.range 256).filter early = [30, 86] := by
  decide +kernel

private theorem filtered {p : Nat → Bool} (r : Nat) (hr : r < 256)
    (cert : (List.range 256).filter p = [30, 86]) :
    p r = true ↔ r = 30 ∨ r = 86 := by
  have mem := List.mem_filter (p := p) (x := r) (as := List.range 256)
  rw [cert] at mem
  simpa [List.mem_range, hr] using mem.symm

theorem sample_iff {r : Nat} (hr : r < 256) :
    center r 20 = false ∧ center r 26 = true ↔ r = 30 ∨ r = 86 := by
  simpa only [sparse, read_eq r 20 (by decide), read_eq r 26 (by decide),
    Bool.and_eq_true, Bool.not_eq_true'] using filtered r hr two_reads

theorem early_iff {r : Nat} (hr : r < 256) :
    ((center r 3 = true ∧ center r 4 = true) ∧ center r 5 = true) ∧
      center r 6 = false ↔ r = 30 ∨ r = 86 := by
  simpa only [early, read_eq r 3 (by decide), read_eq r 4 (by decide),
    read_eq r 5 (by decide), read_eq r 6 (by decide), Bool.and_eq_true,
    Bool.not_eq_true'] using filtered r hr four_reads

/-- The full inverse image of Rule 30's center column. -/
theorem trace_iff {r : Nat} (hr : r < 256) :
    (∀ t, center r t = center 30 t) ↔ r = 30 ∨ r = 86 := by
  constructor
  · intro h
    apply (sample_iff hr).mp
    rw [h 20, h 26]
    exact (sample_iff (r := 30) (by decide)).mpr (.inl rfl)
  · rintro (rfl | rfl)
    · exact fun _ => rfl
    · exact mirror_center

/-- Reading these two bits determines every bit of the center trace. -/
theorem two_determine_all {r : Nat} (hr : r < 256) :
    (center r 20 = false ∧ center r 26 = true) ↔ ∀ t, center r t = center 30 t :=
  (sample_iff hr).trans (trace_iff hr).symm

/-- Through time six suffices, even discarding the first two readings. -/
theorem six_suffice {r : Nat} (hr : r < 256) :
    (∀ t, t ≤ 6 → center r t = center 30 t) ↔ ∀ t, center r t = center 30 t := by
  refine ⟨fun h => (trace_iff hr).mpr ((early_iff hr).mp ?_), fun h t _ => h t⟩
  rw [h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide)]
  exact (early_iff (r := 30) (by decide)).mpr (.inl rfl)

theorem five_fail : (∀ t, t ≤ 5 → center 175 t = center 30 t) ∧
    center 175 6 ≠ center 30 6 := by
  have a : ∀ k : Fin 6, readCenter 175 k.val = readCenter 30 k.val := by decide +kernel
  constructor
  · intro t ht
    rw [← read_eq 175 t (by omega), ← read_eq 30 t (by omega)]
    exact a ⟨t, by omega⟩
  · rw [← read_eq 175 6 (by decide), ← read_eq 30 6 (by decide)]
    decide +kernel

/-- At any one time, a constant rule can match the answer. -/
theorem one_fails (t : Nat) :
    ∃ r, r < 256 ∧ center r t = center 30 t ∧ ¬ (∀ u, center r u = center 30 u) := by
  cases t with
  | zero =>
    exact ⟨0, by decide, rfl, by rw [trace_iff (by decide)]; decide⟩
  | succ t =>
    have white (a b c : Bool) : ruleBit 0 a b c = false := by
      cases a <;> cases b <;> cases c <;> decide
    have black (a b c : Bool) : ruleBit 255 a b c = true := by
      cases a <;> cases b <;> cases c <;> decide
    cases h : center 30 (t+1) with
    | false =>
      exact ⟨0, by decide, by rw [center, evolve, white],
        by rw [trace_iff (by decide)]; decide⟩
    | true =>
      exact ⟨255, by decide, by rw [center, evolve, black],
        by rw [trace_iff (by decide)]; decide⟩

/-! ## Why no earlier pair works

A small set of other rules covers all pairs of times below 26. Each
pair has its own impostor. We do not need to minimize this set.
-/
private def rivals : List Nat := [135,147,25,45,4,126,54,57,109]
private def agrees (r t : Nat) := readCenter r t == readCenter 30 t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cover :
    ∀ i j : Fin 26, rivals.any (fun r => agrees r i.val && agrees r j.val) = true := by
  decide +kernel

private theorem outside : rivals.all (fun r => decide (r < 256 ∧ r ≠ 30 ∧ r ≠ 86)) = true := by
  decide

theorem earlier_pair_fails (i j : Nat) (hi : i < 26) (hj : j < 26) :
    ∃ r, r < 256 ∧ center r i = center 30 i ∧ center r j = center 30 j ∧
      ¬ (∀ u, center r u = center 30 u) := by
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp (cover ⟨i,hi⟩ ⟨j,hj⟩)
  obtain ⟨hbound, h30, h86⟩ := of_decide_eq_true (List.all_eq_true.mp outside r hr)
  refine ⟨r, hbound, ?_, ?_, ?_⟩
  · simpa only [agrees, read_eq r i (by omega), read_eq 30 i (by omega), beq_iff_eq]
      using (Bool.and_eq_true _ _).mp h |>.1
  · simpa only [agrees, read_eq r j (by omega), read_eq 30 j (by omega), beq_iff_eq]
      using (Bool.and_eq_true _ _).mp h |>.2
  · rw [trace_iff hbound]
    exact fun hbad => hbad.elim h30 h86

/-- Orientation is the only missing information. A single extra bit,
one cell right of center at time two, resolves it. -/
theorem orientation {r : Nat} (hr : r < 256)
    (h : center r 20 = false ∧ center r 26 = true) :
    (evolve r blackSeed 2 1 = false ↔ r = 30) := by
  rcases (sample_iff hr).mp h with rfl | rfl <;> decide

/-- A single choice of orientation works for the entire spacetime diagram. -/
theorem whole_diagram {r : Nat} (hr : r < 256) :
    (center r 20 = false ∧ center r 26 = true) ↔
    ((∀ t x, evolve r blackSeed t x = evolve 30 blackSeed t x) ∨
     (∀ t x, evolve r blackSeed t x = evolve 30 blackSeed t (-x))) := by
  constructor
  · intro h
    rcases (sample_iff hr).mp h with rfl | rfl
    · exact .inl fun _ _ => rfl
    · exact .inr mirror
  · intro h
    apply (two_determine_all hr).mpr
    intro t
    rcases h with a | b
    · exact a t 0
    · simpa only [center, Int.neg_zero] using b t 0

/-! ## Consequence for periodic columns -/

theorem to_catalog (t : Nat) (x : Int) : evolve 30 blackSeed t x = Rule30Jen.cell t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have eqn (a b c : Bool) : ruleBit 30 a b c = Rule30Jen.rule a b c := by
      cases a <;> cases b <;> cases c <;> decide
    simp only [evolve, Rule30Jen.cell, ih, eqn]

/-- Among all elementary rules, the two readings characterize exactly
the center sequence in the official prize statements. -/
theorem recognize_prize_center {r : Nat} (hr : r < 256) :
    (center r 20 = false ∧ center r 26 = true) ↔
      ∀ t, center r t = Rule30Prize.center t := by
  rw [two_determine_all hr]
  have eqn (t : Nat) : center 30 t = Rule30Prize.center t := to_catalog t 0
  simp only [eqn]

/-- A two-bit sufficient condition for Jen's conclusion, without being told
which of the 256 elementary rules is running. -/
theorem periodic_column_unique {r : Nat} (hr : r < 256)
    (h : center r 20 = false ∧ center r 26 = true) (j k : Int)
    (hj : Rule30Jen.EventuallyPeriodic fun t => evolve r blackSeed t j)
    (hk : Rule30Jen.EventuallyPeriodic fun t => evolve r blackSeed t k) : j = k := by
  rcases (whole_diagram hr).mp h with a | b
  · simp only [a, to_catalog] at hj hk
    exact Rule30Jen.periodic_column_unique j k hj hk
  · simp only [b, to_catalog] at hj hk
    have neg := Rule30Jen.periodic_column_unique (-j) (-k) hj hk
    omega

end Ruliology.CellularAutomata.Rule30CenterRecognition
