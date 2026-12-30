module

public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# The word `0111` as an orbit of whole numbers

`Rule30PeriodFourSkeleton.C3 w0111` (open) says that no finite left half, driven by the word `0111`, keeps column `-1` in the pattern of that word forever. It
excludes `0111` as a tail of the center column. Here it becomes a statement about one map on the natural numbers.

Write a finite row as a number, nearest cell first. One tick of Rule 30 beside a white wall is `F Y = (Y >>> 1) ^^^ (Y ||| (Y <<< 1))`, the map
`Rule30ZeroBoundary.IntegerForm.F`.

* `c3_iff`: `C3 w0111` holds if and only if no `Y` has `F^(4n) Y % 32` in `{4, 17, 21, 24}` for all `n`.
* `no_0111`: if no `Y` has `F^(4n) Y % 32` in `{4, 17, 24}` for all `n`, then in Rule 30 no row with a white left half has a center that repeats
  `0111` from any tick on. The right half is arbitrary.
  The remainder `21` drops out since the right neighbor of the center is not black at two white ticks in a row (`no_two`).

**Method.** Two ticks into the word, the columns `-1, …, -5` are explicit (compare the deep left collapse in
`Rule30PeriodFourSkeleton`), with one free bit per block. Column `-4` is black only where column `-5` is black, so `x || y` does not see it:
beyond it the row runs as beside a white wall.
The next five cells are functions of two free bits, which gives the four remainders (`residue`). Conversely the first four cells can be put back (`back`).
Such cuts are known for other words, see `Rule30PeriodThreeWestCut` and `Rule30ZeroBoundaryWallCuts`.

Neither statement about the orbits is proved here, and Problem 1 is not decided.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFour0111WhiteWall

open Rule30Ether (wordAt w0111)
open Rule30ZeroBoundary.IntegerForm (F iter testBit_F_zero testBit_F_succ natOfRow testBit_natOfRow)
open Rule30PeriodFourSkeleton (C3 effWord wordAt_effWord wordAt_0111 fits colPattern fits_0011)

/-! ### Rows as numbers -/

theorem pack (M : Nat) (f : Nat → Bool) (h : ∀ i, M ≤ i → f i = false) : ∃ Y : Nat, ∀ i, Y.testBit i = f i := by
  refine ⟨natOfRow (fun k => f (k-1)) M, fun i => ?_⟩
  rw [testBit_natOfRow, Nat.add_sub_cancel]
  by_cases l : i < M
  · simp [l]
  · simp [l, h i (by omega)]

/-! ### The columns beside the word -/

/-- `R t d` is the cell at depth `d` after `t` ticks, column `0` the driver, two ticks into the word. -/
structure Head (R : Nat → Nat → Bool) : Prop where
  step : ∀ t d, R (t+1) (d+1) = xor (R t (d+2)) (R t (d+1) || R t d)
  c0 : ∀ n, R (4*n) 0 = true
  c2 : ∀ n, R (4*n+2) 0 = false
  c3 : ∀ n, R (4*n+3) 0 = true
  a0 : ∀ n, R (4*n) 1 = false
  a1 : ∀ n, R (4*n+1) 1 = true
  a3 : ∀ n, R (4*n+3) 1 = false

variable {R : Nat → Nat → Bool}

/-- the free bit of block `n` -/
def bit (R : Nat → Nat → Bool) (n : Nat) : Bool := !R (4*n+2) 1

theorem Head.left (h : Head R) (t d : Nat) : R t (d+2) = xor (R (t+1) (d+1)) (R t (d+1) || R t d) := by
  rw [h.step]; cases R t (d+2) <;> cases R t (d+1) <;> cases R t d <;> rfl

theorem Head.d2 (h : Head R) (n : Nat) :
    R (4*n) 2 = false ∧ R (4*n+1) 2 = bit R n ∧ R (4*n+2) 2 = (!bit R n) ∧ R (4*n+3) 2 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.left _ 0, h.a1, h.a0, h.c0]; rfl
  · rw [h.left _ 0, h.a1, bit]; simp
  · rw [h.left _ 0, h.a3, h.c2, bit]; simp
  · rw [h.left _ 0, show 4*n+3+1 = 4*(n+1) by omega, h.a0, h.a3, h.c3]; rfl

theorem Head.d3 (h : Head R) (n : Nat) :
    R (4*n) 3 = bit R n ∧ R (4*n+1) 3 = bit R n ∧ R (4*n+2) 3 = bit R n ∧ R (4*n+3) 3 = true := by
  obtain ⟨p0, p1, p2, p3⟩ := h.d2 n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.left _ 1, p1, p0, h.a0]; simp
  · rw [h.left _ 1, p2, p1, h.a1]; simp
  · rw [h.left _ 1, p3, p2]; unfold bit; simp
  · rw [h.left _ 1, show 4*n+3+1 = 4*(n+1) by omega, (h.d2 (n+1)).1, p3]; rfl

theorem Head.d4 (h : Head R) (n : Nat) :
    R (4*n) 4 = false ∧ R (4*n+1) 4 = false ∧ R (4*n+2) 4 = false ∧ R (4*n+3) 4 = !bit R (n+1) := by
  obtain ⟨p0, p1, p2, p3⟩ := h.d2 n
  obtain ⟨q0, q1, q2, q3⟩ := h.d3 n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.left _ 2, q1, q0, p0]; simp
  · rw [h.left _ 2, q2, q1, p1]; simp
  · rw [h.left _ 2, q3, q2, p2]; simp
  · rw [h.left _ 2, show 4*n+3+1 = 4*(n+1) by omega, (h.d3 (n+1)).1, q3]; simp

theorem Head.d5 (h : Head R) (n : Nat) :
    R (4*n) 5 = bit R n ∧ R (4*n+1) 5 = bit R n ∧ R (4*n+2) 5 = (!xor (bit R n) (bit R (n+1))) ∧ R (4*n+3) 5 = true := by
  obtain ⟨p0, p1, p2, p3⟩ := h.d3 n
  obtain ⟨q0, q1, q2, q3⟩ := h.d4 n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.left _ 3, q1, q0, p0]; simp
  · rw [h.left _ 3, q2, q1, p1]; simp
  · rw [h.left _ 3, q3, q2, p2]; cases bit R n <;> cases bit R (n+1) <;> rfl
  · rw [h.left _ 3, show 4*n+3+1 = 4*(n+1) by omega, (h.d4 (n+1)).1, q3, p3]; simp

/-- **Column `-4` is hidden behind column `-5`.** -/
theorem Head.hidden (h : Head R) (t : Nat) : (R t 5 || R t 4) = R t 5 := by
  obtain ⟨p0, p1, p2, p3⟩ := h.d4 (t/4)
  have q := (h.d5 (t/4)).2.2.2
  rcases (show t = 4*(t/4) ∨ t = 4*(t/4)+1 ∨ t = 4*(t/4)+2 ∨ t = 4*(t/4)+3 by omega) with e | e | e | e <;> rw [e]
  · rw [p0, Bool.or_false]
  · rw [p1, Bool.or_false]
  · rw [p2, Bool.or_false]
  · rw [q]; rfl

/-- the five cells beyond column `-4` at the start of a block -/
theorem Head.five (h : Head R) (n : Nat) :
    R (4*n) 6 = false ∧ R (4*n) 7 = (!xor (bit R n) (bit R (n+1))) ∧ R (4*n) 8 = (!bit R n && bit R (n+1)) ∧ R (4*n) 9 = (bit R n || bit R (n+1)) := by
  obtain ⟨p0, p1, p2, p3⟩ := h.d5 n
  have six := fun t => h.left t 4
  simp only [h.hidden] at six
  have s0 := six (4*n)
  have s1 := six (4*n+1)
  have s2 := six (4*n+2)
  have s3 := six (4*n+3)
  rw [p1, p0] at s0
  rw [p2, p1] at s1
  rw [p3, p2] at s2
  rw [show 4*n+3+1 = 4*(n+1) by omega, (h.d5 (n+1)).1, p3] at s3
  have t0 := h.left (4*n) 5
  have t1 := h.left (4*n+1) 5
  have t2 := h.left (4*n+2) 5
  rw [s1, s0, p0] at t0
  rw [s2, s1, p1] at t1
  rw [s3, s2, p2] at t2
  have u0 := h.left (4*n) 6
  have u1 := h.left (4*n+1) 6
  rw [t1, t0, s0] at u0
  rw [t2, t1, s1] at u1
  have v0 := h.left (4*n) 7
  rw [u1, u0, t0] at v0
  refine ⟨s0.trans ?_, t0.trans ?_, u0.trans ?_, v0.trans ?_⟩ <;> cases bit R n <;> cases bit R (n+1) <;> rfl

/-- the remainder that belongs to two free bits -/
def res : Bool → Bool → Nat
  | false, false => 4
  | false, true => 24
  | true, false => 17
  | true, true => 21

theorem res_of_bits (y : Nat) (v w : Bool) (h0 : y.testBit 0 = v) (h1 : y.testBit 1 = false) (h2 : y.testBit 2 = (!xor v w)) (h3 : y.testBit 3 = (!v && w))
    (h4 : y.testBit 4 = (v || w)) : y % 32 = res v w := by
  have fin : ∀ v w : Bool, ∀ r : Fin 32, (r.1.testBit 0 = v ∧ r.1.testBit 1 = false ∧ r.1.testBit 2 = (!xor v w) ∧ r.1.testBit 3 = (!v && w) ∧
      r.1.testBit 4 = (v || w)) → r.1 = res v w := by decide
  have m : ∀ i, i < 5 → (y % 32).testBit i = y.testBit i := fun i hi => by
    rw [show 32 = 2^5 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  exact fin v w ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨(m 0 (by decide)).trans h0, (m 1 (by decide)).trans h1, (m 2 (by decide)).trans h2, (m 3 (by decide)).trans h3,
    (m 4 (by decide)).trans h4⟩

/-- **From the row to the number.** -/
theorem residue (h : Head R) {M : Nat} (fin : ∀ d, M ≤ d → R 0 d = false) : ∃ Y, ∀ n, iter F (4*n) Y % 32 = res (bit R n) (bit R (n+1)) := by
  obtain ⟨Y, hY⟩ := pack M (fun i => R 0 (i+5)) fun i hi => fin _ (by omega)
  have all : ∀ t i, (iter F t Y).testBit i = R t (i+5) := by
    intro t
    induction t with
    | zero => exact hY
    | succ t ih =>
      intro i
      cases i with
      | zero => rw [iter, testBit_F_zero, ih, ih, h.step t 4, h.hidden]
      | succ i => rw [iter, testBit_F_succ, ih, ih, ih, h.step t (i+5)]
  refine ⟨Y, fun n => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := h.five n
  exact res_of_bits _ _ _ ((all _ 0).trans (h.d5 n).1) ((all _ 1).trans p1) ((all _ 2).trans p2) ((all _ 3).trans p3) ((all _ 4).trans p4)

/-! ### From the number back to the row -/

/-- the nearest cell of the reduced row for five ticks, from the remainder -/
theorem block {y : Nat} {v w : Bool} (h : y % 32 = res v w) :
    y.testBit 0 = v ∧ (F y).testBit 0 = v ∧ (F (F y)).testBit 0 = (!xor v w) ∧ (F (F (F y))).testBit 0 = true ∧ (F (F (F (F y)))).testBit 0 = w := by
  have m : ∀ i, i < 5 → y.testBit i = (res v w).testBit i := fun i hi => by
    rw [← h, show 32 = 2^5 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have m0 := m 0 (by decide)
  have m1 := m 1 (by decide)
  have m2 := m 2 (by decide)
  have m3 := m 3 (by decide)
  have m4 := m 4 (by decide)
  have a0 := testBit_F_zero y
  have a1 := testBit_F_succ y 0
  have a2 := testBit_F_succ y 1
  have a3 := testBit_F_succ y 2
  simp only [Nat.reduceAdd, m0, m1, m2, m3, m4] at a0 a1 a2 a3
  have b0 := testBit_F_zero (F y)
  have b1 := testBit_F_succ (F y) 0
  have b2 := testBit_F_succ (F y) 1
  simp only [Nat.reduceAdd, a0, a1, a2, a3] at b0 b1 b2
  have c0 := testBit_F_zero (F (F y))
  have c1 := testBit_F_succ (F (F y)) 0
  simp only [Nat.reduceAdd, b0, b1, b2] at c0 c1
  have d0 := testBit_F_zero (F (F (F y)))
  rw [c0, c1] at d0
  rw [m0, a0, b0, c0, d0]
  cases v <;> cases w <;> decide

/-- the row at depth `d` after `t` ticks beside the driver `e` -/
def drive (e : Nat → Bool) (r : Nat → Bool) : Nat → Nat → Bool
  | 0, d => if d = 0 then e 0 else r d
  | t+1, 0 => e (t+1)
  | t+1, d+1 => xor (drive e r t (d+2)) (drive e r t (d+1) || drive e r t d)

theorem drive_zero (e r : Nat → Bool) (t : Nat) : drive e r t 0 = e t := by cases t <;> rfl

/-- the first four cells in front of the reduced row -/
def front (Y : Nat) (d : Nat) : Bool := if d = 3 then Y.testBit 0 else if d ≤ 4 then false else Y.testBit (d-5)

/-- **Four cells put back in front of the reduced row give the columns of the word again.** -/
theorem back {Y : Nat} {u : Nat → Bool} (h : ∀ n, iter F (4*n) Y % 32 = res (u n) (u (n+1))) {D : Nat → Nat → Bool}
    (st : ∀ t d, D (t+1) (d+1) = xor (D t (d+2)) (D t (d+1) || D t d)) (init : ∀ d, D 0 (d+1) = front Y (d+1))
    (e0 : ∀ n, D (4*n) 0 = true) (e2 : ∀ n, D (4*n+2) 0 = false) (e3 : ∀ n, D (4*n+3) 0 = true) : Head D := by
  -- one tick, if column 4 is hidden
  have deep : ∀ t, (∀ i, D t (i+5) = (iter F t Y).testBit i) → ((iter F t Y).testBit 0 || D t 4) = (iter F t Y).testBit 0 →
      ∀ i, D (t+1) (i+5) = (iter F (t+1) Y).testBit i := fun t a b i => by
    cases i with
    | zero => rw [st, iter, testBit_F_zero, show D t (4+2) = _ from a 1, show D t (4+1) = _ from a 0, b]
    | succ i => rw [st, iter, testBit_F_succ, show D t (i+5+2) = _ from a (i+2), show D t (i+5+1) = _ from a (i+1), a i]
  have key : ∀ n, (D (4*n) 1 = false ∧ D (4*n) 2 = false ∧ D (4*n) 3 = u n ∧ D (4*n) 4 = false ∧
      ∀ i, D (4*n) (i+5) = (iter F (4*n) Y).testBit i) →
      D (4*n+1) 1 = true ∧ D (4*n+3) 1 = false ∧
      (D (4*(n+1)) 1 = false ∧ D (4*(n+1)) 2 = false ∧ D (4*(n+1)) 3 = u (n+1) ∧ D (4*(n+1)) 4 = false ∧
      ∀ i, D (4*(n+1)) (i+5) = (iter F (4*(n+1)) Y).testBit i) := by
    rintro n ⟨p1, p2, p3, p4, p5⟩
    obtain ⟨b0, b1, b2, b3, b4⟩ := block (h n)
    have q5 := deep _ p5 (by rw [p4, Bool.or_false])
    have q1 := st (4*n) 0
    have q2 := st (4*n) 1
    have q3 := st (4*n) 2
    have q4 := st (4*n) 3
    simp only [Nat.reduceAdd, p1, p2, p3, p4, e0, show D (4*n) 5 = _ from p5 0, b0] at q1 q2 q3 q4
    have q4 : D (4*n+1) 4 = false := q4.trans (by cases u n <;> rfl)
    have r5 := deep _ q5 (by rw [q4, Bool.or_false])
    have r1 := st (4*n+1) 0
    have r2 := st (4*n+1) 1
    have r3 := st (4*n+1) 2
    have r4 := st (4*n+1) 3
    simp only [Nat.reduceAdd, q1, q2, q3, q4, show D (4*n+1) 5 = u n from (q5 0).trans b1] at r1 r2 r3 r4
    have r4 : D (4*n+2) 4 = false := r4.trans (by cases u n <;> rfl)
    have s5 := deep _ r5 (by rw [r4, Bool.or_false])
    have s1 := st (4*n+2) 0
    have s2 := st (4*n+2) 1
    have s3 := st (4*n+2) 2
    have s4 := st (4*n+2) 3
    simp only [Nat.reduceAdd, r1, r2, r3, r4, e2, show D (4*n+2) 5 = _ from (r5 0).trans b2] at s1 s2 s3 s4
    have t5 := deep _ s5 (by rw [show (iter F (4*n+2+1) Y).testBit 0 = true from b3]; rfl)
    have t1 := st (4*n+3) 0
    have t2 := st (4*n+3) 1
    have t3 := st (4*n+3) 2
    have t4 := st (4*n+3) 3
    simp only [Nat.reduceAdd, s1, s2, s3, s4, e3, show D (4*n+3) 5 = true from (s5 0).trans b3] at t1 t2 t3 t4
    refine ⟨q1.trans rfl, s1.trans ?_, t1.trans ?_, t2.trans ?_, t3.trans ?_, t4.trans ?_, t5⟩ <;> cases u n <;> cases u (n+1) <;> rfl
  have start : ∀ n, D (4*n) 1 = false ∧ D (4*n) 2 = false ∧ D (4*n) 3 = u n ∧ D (4*n) 4 = false ∧
      ∀ i, D (4*n) (i+5) = (iter F (4*n) Y).testBit i := by
    intro n
    induction n with
    | zero => exact ⟨init 0, init 1, (init 2).trans (block (h 0)).1, init 3, fun i => (init (i+4)).trans (by simp [front, iter])⟩
    | succ n ih => exact (key n ih).2.2
  exact ⟨st, e0, e2, e3,
    fun n => (start n).1, fun n => (key n (start n)).1, fun n => (key n (start n)).2.1⟩

/-! ### The open left statement of the kit -/

/-- the remainders of a surviving number, with their bits -/
theorem legal {Y : Nat} (h : ∀ n, iter F (4*n) Y % 32 ∈ [4, 17, 21, 24]) (n : Nat) :
    iter F (4*n) Y % 32 = res ((iter F (4*n) Y).testBit 0) ((iter F (4*(n+1)) Y).testBit 0) := by
  have ex : ∃ v w, iter F (4*n) Y % 32 = res v w := by
    have q := h n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at q
    rcases q with q | q | q | q
    · exact ⟨false, false, q⟩
    · exact ⟨true, false, q⟩
    · exact ⟨true, true, q⟩
    · exact ⟨false, true, q⟩
  obtain ⟨v, w, q⟩ := ex
  obtain ⟨b0, -, -, -, b4⟩ := block q
  rw [b0, show (iter F (4*(n+1)) Y).testBit 0 = w from b4]; exact q

theorem res_mem (v w : Bool) : res v w ∈ [4, 17, 21, 24] := by cases v <;> cases w <;> decide

/-- the driver of `C3 w0111` -/
theorem eff (k : Nat) : wordAt (effWord w0111) k = decide (k % 4 = 1 ∨ k % 4 = 2) := by
  rw [wordAt_effWord, wordAt_0111, wordAt_0111]
  have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [h, Nat.add_mod]

theorem drive_white {e r : Nat → Bool} {M : Nat} (pos : 0 < M) (h : ∀ d, M ≤ d → r d = false) : ∀ t d, M + t ≤ d → 0 < d → drive e r t d = false
  | 0, d, hd, h0 => by rw [drive, ite_eq_right (by omega)]; exact h d hd
  | t+1, d+1, hd, _ => by
    rw [drive, drive_white pos h t (d+2) (by omega) (by omega), drive_white pos h t (d+1) (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos d with e | e
    · omega
    · rw [drive_white pos h t d (by omega) e]; rfl

/-- a driven left half, read by depth, from any tick on -/
theorem half_step (c : Nat → Bool) (s : Int → Bool) (t d : Nat) :
    Rule30DrivenLeft.L c s (t+1) (-((d+1 : Nat) : Int)) =
      xor (Rule30DrivenLeft.L c s t (-((d+2 : Nat) : Int))) (Rule30DrivenLeft.L c s t (-((d+1 : Nat) : Int)) || Rule30DrivenLeft.L c s t (-(d : Int))) := by
  rw [Rule30DrivenLeft.L_succ (by omega), show -((d+1 : Nat) : Int) - 1 = -((d+2 : Nat) : Int) by omega, show -((d+1 : Nat) : Int) + 1 = -(d : Int) by omega]; rfl

theorem half_white {c : Nat → Bool} {s : Int → Bool} {M : Nat} (h : ∀ p : Int, p < -(M : Int) → s p = false) :
    ∀ t (p : Int), p < -((M + t : Nat) : Int) → Rule30DrivenLeft.L c s t p = false
  | 0, p, hp => by rw [Rule30DrivenLeft.L_zero (by omega)]; exact h p (by omega)
  | t+1, p, hp => by
    rw [Rule30DrivenLeft.L_succ (by omega), half_white h t _ (by omega), half_white h t _ (by omega), half_white h t _ (by omega)]; rfl

/-- **The open statement `C3 w0111` is a statement about the orbits of one map on the natural numbers.** -/
theorem c3_iff : C3 w0111 ↔ ¬ ∃ Y, ∀ n, iter F (4*n) Y % 32 ∈ [4, 17, 21, 24] := by
  constructor
  · rintro H ⟨Y, hY⟩
    let e : Nat → Bool := fun k => wordAt (effWord w0111) (k+2)
    have hd : Head (drive e (front Y)) := by
      refine back (legal hY) (fun _ _ => rfl) (fun d => ite_eq_right (by omega)) (fun n => ?_) (fun n => ?_) fun n => ?_ <;> rw [drive_zero] <;>
        simp only [e, eff, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
    let s : Int → Bool := fun p => drive e (front Y) 2 p.natAbs
    have same : ∀ t d : Nat, Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) k) s t (-(d : Int)) = drive e (front Y) (t+2) d := by
      intro t
      induction t with
      | zero =>
        intro d
        cases d with
        | zero => exact (Rule30DrivenLeft.L_col0 0).trans (by rw [drive_zero]; decide)
        | succ d => rw [Rule30DrivenLeft.L_zero (by omega)]; show drive _ _ 2 (Int.natAbs _) = _; rw [Int.natAbs_neg, Int.natAbs_natCast]
      | succ t ih =>
        intro d
        cases d with
        | zero =>
          rw [drive_zero]; refine (Rule30DrivenLeft.L_col0 (t+1)).trans ?_
          simp only [e, eff]; exact decide_eq_decide.mpr (by omega)
        | succ d => rw [half_step, ih, ih, ih]; rfl
    refine H s ⟨Y+7, fun p hp => ?_⟩ ⟨0, fun k _ => ?_⟩
    · refine drive_white (M := Y+5) (by omega) (fun d hd => ?_) 2 _ (by omega) (by omega)
      rw [front, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega)))
    · rw [fits_0011 w0111 (Or.inr rfl), show (-1 : Int) = -((1 : Nat) : Int) from rfl, same]
      have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases this with q | q | q | q
      · simp [q]
      · rw [show k + 2 = 4*(k/4)+3 by omega, hd.a3]; simp [q]
      · rw [show k + 2 = 4*(k/4+1) by omega, hd.a0]; simp [q]
      · rw [show k + 2 = 4*(k/4+1)+1 by omega, hd.a1]; simp [q]
  · rintro H s ⟨M, hM⟩ ⟨K, hK⟩
    let R : Nat → Nat → Bool := fun t d => Rule30DrivenLeft.L (fun k => wordAt (effWord w0111) k) s (4*K+2+t) (-(d : Int))
    have col : ∀ t, R t 0 = wordAt (effWord w0111) (4*K+2+t) := fun t => Rule30DrivenLeft.L_col0 _
    have one : ∀ t, fits (colPattern w0111) ((4*K+2+t) % 4) (R t 1) = true := fun t => hK _ (by omega)
    simp only [fits_0011 w0111 (Or.inr rfl)] at one
    have hd : Head R := by
      refine ⟨fun t d => half_step _ s (4*K+2+t) d, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
      · rw [col, eff]; exact decide_eq_true (by omega)
      · rw [col, eff]; exact decide_eq_false (by omega)
      · rw [col, eff]; exact decide_eq_true (by omega)
      · have := one (4*n); rw [show (4*K+2+4*n) % 4 = 2 by omega] at this; simpa using this
      · have := one (4*n+1); rw [show (4*K+2+(4*n+1)) % 4 = 3 by omega] at this; simpa using this
      · have := one (4*n+3); rw [show (4*K+2+(4*n+3)) % 4 = 1 by omega] at this; simpa using this
    obtain ⟨Y, hY⟩ := residue hd (M := M+(4*K+2)+1) fun d hd => half_white hM (4*K+2) _ (by omega)
    exact H ⟨Y, fun n => by rw [hY]; exact res_mem _ _⟩

/-! ### Rule 30 with any right half -/

section Full
variable {x : Nat → Int → Bool} (step : ∀ t p, x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1)))
include step

/-- **The right neighbor is never black at two white ticks of the word in a row.** -/
theorem no_two {T : Nat} (h : ∀ t, x (T+t) 0 = wordAt w0111 t) (n : Nat) (a : x (T+4*n) 1 = true) : x (T+4*(n+1)) 1 = false := by
  have c0 : x (T+4*n) 0 = false := by rw [h, wordAt_0111]; exact decide_eq_false (by omega)
  have c1 : x (T+4*n+1) 0 = true := by rw [Nat.add_assoc, h, wordAt_0111]; exact decide_eq_true (by omega)
  have c2 : x (T+4*n+2) 0 = true := by rw [Nat.add_assoc, h, wordAt_0111]; exact decide_eq_true (by omega)
  have c3 : x (T+4*n+3) 0 = true := by rw [Nat.add_assoc, h, wordAt_0111]; exact decide_eq_true (by omega)
  have s1 := fun t => step t 1
  have s2 := fun t => step t 2
  simp only [show (1:Int)-1 = 0 from rfl, show (1:Int)+1 = 2 from rfl] at s1
  simp only [show (2:Int)-1 = 1 from rfl] at s2
  have a1 : x (T+4*n+1) 1 = true := by rw [s1, c0, a]; rfl
  have a2 : x (T+4*n+2) 1 = false := by rw [s1 (T+4*n+1), c1, a1]; rfl
  have a3 := s1 (T+4*n+2)
  have b3 := s2 (T+4*n+2)
  rw [c2, a2] at a3
  rw [a2] at b3
  rw [show T+4*(n+1) = T+4*n+3+1 by omega, s1, c3, a3, b3]
  cases x (T+4*n+2) 2 <;> rfl

/-- **If no number keeps its remainder in `{4, 17, 24}`, no row with a white left half has a center that repeats `0111` from any tick on.** -/
theorem no_0111 (O : ¬ ∃ Y, ∀ n, iter F (4*n) Y % 32 ∈ [4, 17, 24]) {M : Nat} (white : ∀ p : Int, p < -(M : Int) → x 0 p = false) (T : Nat) :
    ¬ ∀ t, x (T+t) 0 = wordAt w0111 t := by
  intro h
  have grow : ∀ t (p : Int), p < -((M+t : Nat) : Int) → x t p = false := by
    intro t
    induction t with
    | zero => exact white
    | succ t ih => intro p hp; rw [step, ih _ (by omega), ih _ (by omega), ih _ (by omega)]; rfl
  have c : ∀ t, x (T+t) 0 = decide (1 ≤ t % 4) := fun t => by rw [h, wordAt_0111]
  have near : ∀ t, x (T+t) (-1) = xor (x (T+(t+1)) 0) (x (T+t) 0 || x (T+t) 1) := fun t => by
    rw [← Nat.add_assoc, step (T+t) 0, show (0:Int)-1 = -1 from rfl, show (0:Int)+1 = 1 from rfl]
    cases x (T+t) (-1) <;> cases x (T+t) 0 <;> cases x (T+t) 1 <;> rfl
  let R : Nat → Nat → Bool := fun t d => x (T+(2+t)) (-(d : Int))
  have col : ∀ t, R t 0 = decide (1 ≤ (2+t) % 4) := fun t => c (2+t)
  have one : ∀ t, R t 1 = xor (decide (1 ≤ (2+t+1) % 4)) (decide (1 ≤ (2+t) % 4) || x (T+(2+t)) 1) := fun t => by
    rw [← c, ← c]; exact near (2+t)
  have hd : Head R := by
    refine ⟨fun t d => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
    · show x (T+(2+t)+1) _ = _
      rw [step, show -((d+1 : Nat) : Int) - 1 = -((d+2 : Nat) : Int) by omega, show -((d+1 : Nat) : Int) + 1 = -(d : Int) by omega]
    · rw [col]; exact decide_eq_true (by omega)
    · rw [col]; exact decide_eq_false (by omega)
    · rw [col]; exact decide_eq_true (by omega)
    · rw [one, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
    · rw [one, decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
    · rw [one, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
  have hb : ∀ n, bit R n = x (T+4*(n+1)) 1 := fun n => by
    rw [bit, one, decide_eq_true (by omega), decide_eq_false (by omega), show 2+(4*n+2) = 4*(n+1) by omega]; simp
  obtain ⟨Y, hY⟩ := residue hd (M := M+(T+2)+1) fun d hd => grow (T+2) _ (by omega)
  refine O ⟨Y, fun n => ?_⟩
  rw [hY, hb, hb]
  cases p : x (T+4*(n+1)) 1
  · cases x (T+4*(n+1+1)) 1 <;> decide
  · rw [no_two step h (n+1) p]; decide

end Full

/-- the single black cell -/
theorem center_not_0111 (O : ¬ ∃ Y, ∀ n, iter F (4*n) Y % 32 ∈ [4, 17, 24]) (T : Nat) : ¬ ∀ t, Rule30Jen.cell (T+t) 0 = wordAt w0111 t :=
  no_0111 (x := Rule30Jen.cell) (fun _ _ => rfl) O (M := 0) (fun p hp => Rule30Jen.cell_eq_false_of_lt 0 p hp) T

end Ruliology.CellularAutomata.Rule30PeriodFour0111WhiteWall
