module

public import Ruliology.CellularAutomata.Rule30RequiredGapLogic

/-!
# Rule 30 pulse trains with gaps seven or at least ten

A pulse is one black cell followed by q white cells in the same column. For an arbitrary
infinite sequence of pulses of the stated lengths (no periodicity assumption), the OR of
the column and its right neighbour eventually has just two white ticks after each pulse,
or all remaining gaps are seven and the OR has five white ticks after each pulse.
Number pulses from zero. In the second case the delay is five from pulse 8.
A gap of at least ten at pulse k ≥ 8 forces delay two from k+7, apart from at most
one pulse of delay one. The width-13 calculation closes a union under another white
step to cover unbounded gaps. Three exceptional strips give the delay-five branch.

The exclusion of periodic lists uses masked Jen and needs only a leftmost black cell.
The nonempty list may have any length, with arbitrary onset, phase and site.

Contributed by Dusty Galindo with OpenAI Codex. Partial result for Problem 1.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SevenLong

open Rule30Jen Rule30Realization Rule30StripCertificates
open Rule30FastImage Rule30FiniteStrips Rule30FiniteMaskedJen
open Rule30RequiredGapLogic.RunFamilies Rule30RequiredGapLogic.StripInclusion

/-- Gap lengths count white ticks only. -/
def Permitted (g : Nat) : Prop := g = 7 ∨ 10 ≤ g

namespace SevenLong

/-! ## Finite computation

Strip indices have bit zero at the first cell to the right of the driving column.
Sets are natural numbers with one bit for each of the 8192 possible strips. -/

/-- Image after a pulse and g white inputs, allowing an arbitrary far boundary. -/
def after (S : Nat) : Nat → Nat
  | 0 => fimage 13 true S
  | g+1 => fimage 13 false (after S g)

/-- A candidate invariant set for an arbitrarily long white continuation. -/
def long (S : Nat) := after S 10 ||| after S 11 ||| after S 12 ||| after S 13

def step (S : Nat) := after S 7 ||| long S

def go : Nat → Nat → Nat
  | 0, S => S
  | n+1, S => step (go n S)

/-- This test is essential. Gap 13 is not assumed to bound the input. -/
def valid (S : Nat) := sub (fimage 13 false (long S)) (long S)

def pass : Nat → Nat → Bool
  | 0, _ => true
  | n+1, S => pass n S && valid (go n S)

def stable (S : Nat) := valid S && sub (step S) S

/-- Test that the first eastern cell is white for ticks 1,...,d,
then black at tick d+1. It stays black under further white inputs. -/
def profile (S d : Nat) :=
  (List.range (d+1)).all fun k =>
    sub (after S k) (if d ≤ k then bm 0 13 else fullSet 13 ^^^ bm 0 13)

def A := go 8 (fullSet 13)
def D := (1 <<< 799) ||| (1 <<< 4895) ||| (1 <<< 6175)
def H := A ^^^ D
def U := go 6 H
def C := U &&& bm 0 13 &&& (bm 1 13 ||| bm 2 13)
def X := U ^^^ C
def E := go 3 X

set_option maxHeartbeats 5000000 in
theorem certificate :
    pass 8 (fullSet 13) = true ∧
    stable A = true ∧ sub A (H ||| D) = true ∧ sub (long A) H = true ∧
    pass 6 H = true ∧ stable U = true ∧ sub U (X ||| C) = true ∧
    valid X = true ∧ sub (step X) E = true ∧ stable E = true ∧
    profile D 5 = true ∧ profile C 2 = true ∧ profile X 1 = true ∧ profile E 2 = true := by
  decide +kernel

/-! ## Reading the certificate on a physical spacetime diagram -/

variable {x : Int → Bool} {j : Int} {s : Nat} {q : Nat → Nat}

def Hits (x : Int → Bool) (j : Int) (s : Nat) (q : Nat → Nat) (S n : Nat) :=
  S.testBit (samples x j s 13 q n) = true

theorem or_mem {S T r : Nat} : (S ||| T).testBit r = true ↔
    S.testBit r = true ∨ T.testBit r = true := by
  simp [Nat.testBit_or]

theorem cell (f : Fitted x j s q) (n i : Nat) (hi : i ≤ q n) :
    evol x (s + stamp q n + i) j = decide (i = 0) := by
  rw [Nat.add_assoc, f, clock_at q n i hi]

theorem push {S t : Nat} {b : Bool}
    (h : S.testBit (row 13 x j t) = true) (hb : evol x t j = b) :
    (fimage 13 b S).testBit (row 13 x j (t+1)) = true := by
  obtain ⟨z, hz⟩ := actual_step 13 x j t
  rw [hz, hb]
  exact fimage_mem (enc_encRow (x := x) 13 t j).1 h z

theorem in_after {S n : Nat} (f : Fitted x j s q) (h : Hits x j s q S n)
    (i : Nat) (hi : i ≤ q n) :
    (after S i).testBit (row 13 x j (s + stamp q n + i + 1)) = true := by
  induction i with
  | zero => exact push h (cell f n 0 (by omega))
  | succ i ih =>
    rw [after]
    exact push (ih (by omega)) (cell f n (i+1) hi)

theorem in_long {S n : Nat} (f : Fitted x j s q) (h : Hits x j s q S n)
    (ok : valid S = true) (g : 10 ≤ q n) : Hits x j s q (long S) (n+1) := by
  have tail (i : Nat) (lo : 10 ≤ i) (hi : i ≤ q n) :
      (long S).testBit (row 13 x j (s + stamp q n + i + 1)) = true := by
    induction lo with
    | refl =>
      rw [long, or_mem, or_mem, or_mem]
      exact Or.inl (Or.inl (Or.inl (in_after f h 10 hi)))
    | @step i lo ih =>
      exact sub_mem ok (push (ih (by omega)) (cell f n (i+1) hi))
  simpa only [Hits, samples, stamp, Nat.add_assoc] using tail (q n) g (by omega)

theorem in_step {S n : Nat} (f : Fitted x j s q) (p : ∀ k, Permitted (q k))
    (h : Hits x j s q S n) (ok : valid S = true) :
    Hits x j s q (step S) (n+1) := by
  rw [Hits, step, or_mem]
  rcases p n with g | g
  · left
    simpa only [samples, stamp, g, Nat.add_assoc] using in_after f h 7 (by omega)
  · exact Or.inr (in_long f h ok g)

theorem in_go {S n : Nat} (f : Fitted x j s q) (p : ∀ k, Permitted (q k))
    (h : Hits x j s q S n) (m : Nat) (ok : pass m S = true) :
    Hits x j s q (go m S) (n+m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [pass, Bool.and_eq_true] at ok
    exact in_step f p (ih ok.1) ok.2

theorem remains {S n : Nat} (f : Fitted x j s q) (p : ∀ k, Permitted (q k))
    (h : Hits x j s q S n) (ok : stable S = true) :
    ∀ i, n ≤ i → Hits x j s q S i := by
  rw [stable, Bool.and_eq_true] at ok
  intro i hi
  induction hi with
  | refl => exact h
  | @step i hi ih => exact sub_mem ok.2 (in_step f p ih ok.1)

/-- The OR block at pulse n has exactly d initial white ticks following the pulse. -/
def Delay (x : Int → Bool) (j : Int) (s : Nat) (q : Nat → Nat) (d n : Nat) :=
  ∀ i, i ≤ q n → orCol x j (s + stamp q n + i) = decide (i = 0 ∨ d < i)

theorem from_profile {S d n : Nat} (f : Fitted x j s q) (h : Hits x j s q S n)
    (ok : profile S d = true) : Delay x j s q d n := by
  have first (k : Nat) (hk : k ≤ d) (hq : k ≤ q n) :
      evol x (s + stamp q n + k + 1) (j+1) = decide (d ≤ k) := by
    have ht := List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))
    have hm := sub_mem ht (in_after f h k hq)
    have e := enc_encRow (x := x) 13 (s + stamp q n + k + 1) j
    have bit : (row 13 x j (s + stamp q n + k + 1)).testBit 0 =
        evol x (s + stamp q n + k + 1) (j+1) := by
      simpa only [row, Int.natCast_zero, Int.add_zero] using e.2 0 (by decide)
    have bound : row 13 x j (s + stamp q n + k + 1) < 2^13 := e.1
    by_cases last : d ≤ k
    · simpa [last, testBit_bm, bound, bit] using hm
    · simpa [last, Nat.testBit_xor, testBit_fullSet, testBit_bm, bound, bit] using hm
  have later (k : Nat) (hk : d ≤ k) (hq : k ≤ q n) :
      evol x (s + stamp q n + k + 1) (j+1) = true := by
    induction hk with
    | refl => simpa using first d (by omega) hq
    | @step k hk ih =>
      let t := s + stamp q n + k + 1
      have white : evol x t j = false := cell f n (k+1) hq
      change rule (evol x t (j+1-1)) (evol x t (j+1)) (evol x t (j+1+1)) = true
      have black : evol x t (j+1) = true := ih (by omega)
      rw [show j+1-1 = j by omega, white, black]
      simp [rule]
  intro i hi
  rw [orCol, cell f n i hi]
  cases i with
  | zero => simp
  | succ k =>
    rw [← Nat.add_assoc]
    by_cases small : k ≤ d
    · rw [first k small (by omega)]
      simp [Nat.lt_succ_iff]
    · rw [later k (by omega) (by omega)]
      simp [show d < k+1 by omega]

theorem settled (f : Fitted x j s q) (p : ∀ k, Permitted (q k)) :
    ∀ n, 8 ≤ n → Hits x j s q A n := by
  obtain ⟨warm, hold, _⟩ := certificate
  have h0 : Hits x j s q (fullSet 13) 0 := by
    rw [Hits, testBit_fullSet]
    exact decide_eq_true (enc_encRow (x := x) 13 _ j).1
  exact remains f p (in_go f p h0 8 warm) hold

/-- There can be at most one exception, and its delay is exactly one. -/
def Standard (x : Int → Bool) (j : Int) (s : Nat) (q : Nat → Nat) (N : Nat) :=
  ∀ n, N ≤ n → Delay x j s q 2 n ∨
    (Delay x j s q 1 n ∧ ∀ m, n < m → Delay x j s q 2 m)

theorem from_H {k : Nat} (f : Fitted x j s q) (p : ∀ n, Permitted (q n))
    (h : Hits x j s q H k) : Standard x j s q (k+6) := by
  obtain ⟨_, _, _, _, route, keep, splitU, reach, land, stay, _, c, exc, last⟩ := certificate
  intro n hn
  have u := remains f p (in_go f p h 6 route) keep n hn
  rcases or_mem.mp (sub_mem splitU u) with r | r
  · have e : Hits x j s q E (n+1) := sub_mem land (in_step f p (S := X) r reach)
    exact Or.inr ⟨from_profile f r exc, fun m hm => from_profile f (remains f p e stay m hm) last⟩
  · exact Or.inl (from_profile f r c)

theorem standard_tail {k : Nat} (h : Standard x j s q k) :
    ∃ N, ∀ n, N ≤ n → Delay x j s q 2 n := by
  by_cases all : ∀ n, k ≤ n → Delay x j s q 2 n
  · exact ⟨k, all⟩
  · apply Classical.byContradiction
    intro never
    apply all
    intro n hn
    rcases h n hn with r | ⟨_, r⟩
    · exact r
    · exact False.elim (never ⟨n+1, r⟩)

end SevenLong

open SevenLong

variable {x : Int → Bool} {j : Int} {s : Nat} {q : Nat → Nat}

/-- If a gap of length at least ten occurs at pulse k ≥ 8, from pulse k+7
the mask has delay two with at most one exception. -/
theorem seven_long_after_marker (f : Fitted x j s q) (p : ∀ n, Permitted (q n))
    {k : Nat} (late : 8 ≤ k) (g : 10 ≤ q k) : Standard x j s q (k+7) := by
  obtain ⟨_, hold, _, enter, _⟩ := certificate
  rw [stable, Bool.and_eq_true] at hold
  have hit : Hits x j s q H (k+1) := sub_mem enter (in_long f (settled f p k late) hold.1 g)
  exact from_H f p hit

/-- The mask dichotomy for arbitrary input, even without a leftmost black cell.
The second branch can persist only in the all-seven tail. -/
theorem seven_long_dichotomy (f : Fitted x j s q) (p : ∀ n, Permitted (q n)) :
    (∃ N, ∀ n, N ≤ n → Delay x j s q 2 n) ∨
    (∀ n, 8 ≤ n → q n = 7 ∧ Delay x j s q 5 n) := by
  by_cases seen : ∃ k, 8 ≤ k ∧ Hits x j s q H k
  · obtain ⟨k, _, hit⟩ := seen
    exact Or.inl (standard_tail (from_H f p hit))
  · right
    obtain ⟨_, hold, divide, enter, _, _, _, _, _, _, deep, _⟩ := certificate
    rw [stable, Bool.and_eq_true] at hold
    intro n hn
    have a := settled f p n hn
    constructor
    · rcases p n with g | g
      · exact g
      · exact False.elim (seen ⟨n+1, by omega, sub_mem enter (in_long f a hold.1 g)⟩)
    · rcases or_mem.mp (sub_mem divide a) with r | r
      · exact False.elim (seen ⟨n, hn, r⟩)
      · exact from_profile f r deep

/-- No physical column with a leftmost black initial cell can carry a periodic
list of these gaps, regardless of the onset time. -/
theorem seven_long_no_period {lo : Int} (black : x lo = true) (left : ∀ i, i < lo → x i = false)
    (p : ∀ n, Permitted (q n)) {m : Nat} (pos : 0 < m) (per : ∀ n, q (n+m) = q n) :
    ¬ Fitted x j s q := by
  intro f
  have fixed : ∃ d N, ∀ n, N ≤ n → Delay x j s q d n := by
    rcases seven_long_dichotomy f p with r | r
    · exact ⟨2, r⟩
    · exact ⟨5, 8, fun n hn => (r n hn).2⟩
  obtain ⟨d, N, law⟩ := fixed
  have time : 0 < stamp q m := Nat.lt_of_lt_of_le pos (stamp_ge q m)
  have col : EventuallyPeriodic (fun t => evol x t j) := by
    refine ⟨s, stamp q m, time, ?_⟩
    intro t ht
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    change evol x (s + u + stamp q m) j = evol x (s + u) j
    rw [Nat.add_assoc, f, f, clock_period q m per u]
  apply orCol_not_eventuallyPeriodic black left j col
  refine ⟨s + stamp q N, stamp q m, time, ?_⟩
  intro t ht
  obtain ⟨n, i, loc, hi⟩ := locate_cover q (t-s)
  have eq : t = s + stamp q n + i := by omega
  have late : N ≤ n := tail_index q hi (by omega)
  have shifted : t + stamp q m = s + stamp q (n+m) + i := by
    rw [stamp_shift q m per]
    omega
  rw [shifted, law (n+m) (by omega) i (by rw [per]; exact hi), eq, law n late i hi]

/-- Literal words, arbitrary cyclic offset, arbitrary onset, arbitrary site. -/
theorem seven_long_any_rotation {lo : Int} (black : x lo = true)
    (left : ∀ i, i < lo → x i = false) (qs : List Nat) (nonempty : qs ≠ [])
    (ok : ∀ g ∈ qs, Permitted g) (i : Int) (start offset : Nat) :
    ¬ ∀ t, evol x (start+t) i =
      (Rule30ResetMixtures.blocks qs).getD ((offset+t) % (Rule30ResetMixtures.blocks qs).length) false := by
  apply shifted_literal qs nonempty _ start offset
  intro u
  apply seven_long_no_period black left _ (List.length_pos_iff.mpr nonempty) (letters_period qs)
  intro n
  apply ok
  have h := Nat.mod_lt n (List.length_pos_iff.mpr nonempty)
  simp [letters, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem_mem]

end Ruliology.CellularAutomata.Rule30SevenLong
