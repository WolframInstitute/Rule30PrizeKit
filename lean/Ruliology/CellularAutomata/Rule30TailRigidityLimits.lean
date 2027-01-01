module

public import Ruliology.CellularAutomata.Rule30TailRigidity

/-!
# Two facts about tail rigidity: near copies of Rule 30 that lack it, and a weaker condition that is enough

`TailRigid` (`Rule30TailRigidity`) speaks of two rows that are equal far to the left and have the same periodic column
`0`. For Rule 30 it implies Problem 1, and it is open. This module has two facts about it.

* **Near copies.** `near w` follows Rule 30 at every cell up to `w`; beyond `w` every cell copies its right neighbor.
  `near_not_tailRigid`: `near 14` is not tail rigid. `free_choice` is stronger. For every sequence `s` of colors there
  are two rows that are equal left of `-14`, with the same column `0`, which repeats every 291 ticks. Their columns `-1`
  show `s k` and the opposite color at tick `873 * k + 582`. So a proof that Rule 30 is tail rigid has to use the rule
  at some cell beyond `14`, although the condition speaks of columns `0` and `-1` only.
* **A weaker condition.** `SelfRigid` compares a row only with its own later row, one period of column `0` later. It
  follows from `TailRigid` (`selfRigid_of_tailRigid`) and it still implies Problem 1 (`problem1_of_selfRigid`). Rule 90
  does not have it (`rule90_not_selfRigid`). `settles_of_bounded`: for Rule 30 its conclusion holds when the two rows
  are equal at one cell left of `0` from some tick on. So what is open is a difference that visits every cell left of
  `0` at arbitrarily late ticks.

**What is not proved.** Nothing here decides whether Rule 30 is tail rigid or self rigid, or whether `near 14` is
self rigid. Nothing is claimed about the far left of the rows of `free_choice`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TailRigidityLimits

open Rule30Jen (EventuallyPeriodic rule)
open Rule30Realization (evol seed evol_seed)
open Rule30Rule210Clock (run90)
open Rule30SingleRowComplexity (r90Cell)
open Rule30SelfCopy (r90_zero r90_outside r90_side_not_periodic)
open Rule30TailRigidity (TailRigid eventuallyPeriodic_of_add run90_r90Cell)

/-! ## A weaker condition that is enough -/

/-- If column `0` repeats with period `P`, and the row is equal to the row `P` ticks later far to the left, then
column `-1` is eventually periodic. -/
def SelfRigid (E : (Int → Bool) → Nat → Int → Bool) : Prop :=
  ∀ (x : Int → Bool) (P : Nat), 0 < P → (∀ t, E x (t + P) 0 = E x t 0) →
    (∃ n : Int, ∀ p, p < n → E x P p = x p) → EventuallyPeriodic fun t => E x t (-1)

private theorem evol_add (x : Int → Bool) (a t : Nat) (i : Int) : evol (evol x a) t i = evol x (a + t) i :=
  congrFun (Rule30FiniteRoots.evol_add x a t) i

/-- The condition is weaker than tail rigidity. -/
theorem selfRigid_of_tailRigid (h : TailRigid evol) : SelfRigid evol := by
  intro x P hP per ⟨n, far⟩
  rcases h x (evol x P) ⟨n, fun p hp => (far p hp).symm⟩ (fun t => by rw [evol_add, Nat.add_comm, per]) ⟨P, hP, per⟩
    with ⟨T, e⟩ | e | e
  · exact ⟨T, P, hP, fun t ht => by
      have := e t ht
      rw [evol_add, Nat.add_comm] at this
      exact this.symm⟩
  · exact e
  · exact eventuallyPeriodic_of_add P (by simpa only [evol_add] using e)

/-- **The weaker condition is enough.** If Rule 30 is self rigid, then column `0` of a row with a leftmost black cell
never repeats. -/
theorem no_periodic_zero (h : SelfRigid evol) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) : ¬ EventuallyPeriodic fun t => evol x t 0 := by
  rintro ⟨T, P, hP, per⟩
  have white {t : Nat} {p : Int} := Rule30FiniteConfigs.evol_eq_false_of_lt hzero t p
  refine Rule30FiniteConfigs.jen hlo hzero (-1) 0 (by decide) ⟨eventuallyPeriodic_of_add T ?_, T, P, hP, per⟩
  have := h (evol x T) P hP (fun t => by rw [evol_add, evol_add, ← Nat.add_assoc]; exact per _ (by omega))
    ⟨lo - (T + P : Nat), fun p hp => by rw [evol_add, white (by omega), white (by omega)]⟩
  simpa only [evol_add] using this

/-- **If Rule 30 is self rigid, then Problem 1 holds.** -/
theorem problem1_of_selfRigid (h : SelfRigid evol) : Rule30Prize.Problem1 := by
  have := no_periodic_zero h (x := seed) (lo := 0) (by decide) (fun p hp => decide_eq_false (by omega))
  simp only [evol_seed] at this
  exact this

/-- **The bounded case.** If column `0` repeats with period `P`, and the rows `t` and `t + P` are equal at one cell
`-K - 1` from tick `T` on, then every column from `-K` to `-1` is eventually periodic. -/
theorem settles_of_bounded {x : Int → Bool} {P K T : Nat} (hP : 0 < P) (per : ∀ t, evol x (t + P) 0 = evol x t 0)
    (far : ∀ t, T ≤ t → evol x (t + P) (-(K : Int) - 1) = evol x t (-(K : Int) - 1)) :
    ∀ m, m < K → EventuallyPeriodic fun t => evol x t (-(K : Int) + m)
  | 0, _ => by
    have := Rule30FiniteConfigs.between_periodic (x := x) (j := -(K : Int) - 1) (k := 0) (by omega)
      ⟨T, P, hP, far⟩ ⟨0, P, hP, fun t _ => per t⟩
    rwa [show -(K : Int) - 1 + 1 = -(K : Int) + (0 : Nat) by omega] at this
  | m + 1, h => by
    have := Rule30FiniteConfigs.between_periodic (x := x) (by omega) (settles_of_bounded hP per far m (by omega))
      ⟨0, P, hP, fun t _ => per t⟩
    rwa [show -(K : Int) + m + 1 = -(K : Int) + (m + 1 : Nat) by omega] at this

/-- **Rule 90 is not self rigid**: the row at tick 1 of its triangle. -/
theorem rule90_not_selfRigid : ¬ SelfRigid run90 := by
  intro h
  have zero (t : Nat) : run90 (r90Cell 1) t 0 = false := by rw [run90_r90Cell, Nat.add_comm, r90_zero]
  have := h (r90Cell 1) 1 (by decide) (fun t => by rw [zero, zero])
    ⟨-2, fun p hp => by rw [run90_r90Cell, r90_outside 2 p (by omega), r90_outside 1 p (by omega)]⟩
  exact r90_side_not_periodic (eventuallyPeriodic_of_add 1 (by simpa only [run90_r90Cell] using this))

/-! ## Near copies of Rule 30 -/

/-- Rule 30 at every cell up to `w`; beyond `w` a cell copies its right neighbor. -/
def near (w : Int) (x : Int → Bool) : Nat → Int → Bool
  | 0, i => x i
  | t + 1, i => if i ≤ w then rule (near w x t (i - 1)) (near w x t i) (near w x t (i + 1))
      else near w x t (i + 1)

/-- A board that follows `near w` is the evolution of its first row. -/
theorem near_eq {w : Int} {G : Nat → Int → Bool} (h : ∀ t i, G (t + 1) i =
    if i ≤ w then rule (G t (i - 1)) (G t i) (G t (i + 1)) else G t (i + 1)) :
    ∀ t i, near w (G 0) t i = G t i
  | 0, _ => rfl
  | t + 1, i => by rw [near, near_eq h t, near_eq h t, near_eq h t, h]

/-! ### The data -/

/-- The repeating column `0`: bit `t` is its color at tick `t`, `t < 291`. -/
def col : Nat := 0x5ac7d2f0d054155761e95e542b53690b14a5d64ed21da4a2136105ad0b9eb9f78a2c3bc94
/-- Input from the left at cell `-15`, the same for both rows, for the two kinds of blocks of 873 ticks. -/
def zs (s : Bool) : Nat := if s then
    0x1281ffc805e87d1f36dfdfa29b17165bbb08690f42a832900490d84f68f3bfffdd70f28042503ff900bd0fa3e6dbfbf45362e2cb77610d21e855065200921b09ed1e77fffbae1e50084a07ff2017a1f47cdb7f7e8a6c5c596eec21a43d0aa0ca401243613da3ceffff75c3ca00 else
    0x1281ffc805e87d1f36dfdfa29b17165bbb08690f42a832900490d84f68f3bfffdd70f28002503ff900bd0fa3e6dbfbf45362e2cb77610d21e855065200921b09ed1e77fffbae1e50004a07ff2017a1f47cdb7f7e8a6c5c596eec21a43d0aa0ca401243613da3ceffff75c3ca00
/-- Input from the right at cell `15`, first row. -/
def fs (s : Bool) : Nat := if s then
    0x9000482086100c92800640c0821806162510408e0260711000c1a1381480984a10c3413a2201222624452084044208180438000423100a4242094080050090445080c0006008240013284240821840324a0019030208601858944102380981c440030684e041000418030b04f1 else
    0x9000482086100c92800640c0821806162510408e0260711000c1a1381040010600c2c13c5200090410c201925000c818104300c2c4a20811c04c0e220018342702080020c01858278a400120821840324a0019030208601858944102380981c440030684e041000418030b04f1
/-- Input from the right at cell `15`, second row. -/
def gs (s : Bool) : Nat := if s then
    0x2208058284090420221040c021c0002118805212104a04002804822284060003004120009942120410c201925000c818104300c2c4a20811c04c0e2200183427029013094218682744402444c488a4108088410300870000846201484841281000a012088a1018000248616744 else
    0x2208058284090420221040c021c0002118805212104a04002804822284060000921859d1044100b050812084044208180438000423100a4242094080050090445080c00012430b3a208820160a1024108088410300870000846201484841281000a012088a1018000248616744
/-- The cells `-14` to `14` at the start of every block, first row (bit `i` is cell `i - 14`). -/
def A : Nat := 0x123b175
/-- The same for the second row. -/
def B : Nat := 0x9ba1bdd

/-! ### The cells `-14` to `14` as one number -/

/-- One tick of the 29 cells, with input `z` from the left and `f` from the right. -/
def step (m : Nat) (z f : Bool) : Nat :=
  ((m <<< 1 ||| z.toNat) ^^^ (m ||| (m % 2 ^ 29 ||| f.toNat <<< 29) >>> 1)) % 2 ^ 29

private theorem bit_toNat (b : Bool) (i : Nat) : b.toNat.testBit i = (b && i == 0) := by
  cases b <;> cases i <;> simp [Bool.toNat, Nat.testBit_succ]

theorem step_bit (m : Nat) (z f : Bool) {i : Nat} (hi : i < 29) : (step m z f).testBit i =
    rule (if i = 0 then z else m.testBit (i - 1)) (m.testBit i) (if i = 28 then f else m.testBit (i + 1)) := by
  rw [step, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, bit_toNat, bit_toNat]
  simp only [hi, decide_true, Bool.true_and, rule]
  by_cases h0 : i = 0
  · subst h0; simp [show ¬ (29 : Nat) ≤ 1 by decide]
  · by_cases h1 : i = 28
    · subst h1; simp
    · have a : 1 ≤ i := by omega
      have b : i + 1 < 29 := by omega
      have e : ¬ 28 ≤ i := by omega
      simp [h0, h1, a, b, e, Nat.add_comm 1 i]

/-- The 29 cells under two input columns. -/
def mid (z f : Nat → Bool) (m : Nat) : Nat → Nat
  | 0 => m
  | t + 1 => step (mid z f m t) (z t) (f t)

/-! ### The whole board -/

/-- The columns `-15`, `-16`, ... from column `z = -15` and `h t = z t ||` (column `-14` at tick `t`). -/
def left (z h : Nat → Bool) : Nat → Nat → Bool
  | 0, t => z t
  | 1, t => xor (z (t + 1)) (h t)
  | j + 2, t => xor (left z h (j + 1) (t + 1)) (left z h (j + 1) t || left z h j t)

def board (z f : Nat → Bool) (m t : Nat) (i : Int) : Bool :=
  if i < -14 then left z (fun t => z t || (mid z f m t).testBit 0) (-15 - i).toNat t
  else if i ≤ 14 then (mid z f m t).testBit (i + 14).toNat
  else f (t + (i - 15).toNat)

theorem board_rule (z f : Nat → Bool) (m t : Nat) (i : Int) : board z f m (t + 1) i =
    if i ≤ 14 then rule (board z f m t (i - 1)) (board z f m t i) (board z f m t (i + 1))
      else board z f m t (i + 1) := by
  by_cases h1 : i < -14
  · obtain ⟨j, hj⟩ : ∃ j : Nat, i = -15 - (j : Int) := ⟨(-15 - i).toNat, by omega⟩
    subst hj
    rw [ite_eq_left (by omega)]
    have e0 (t : Nat) : board z f m t (-15 - (j : Int)) =
        left z (fun t => z t || (mid z f m t).testBit 0) j t := by
      rw [board, ite_eq_left h1]; congr 1; omega
    have e1 (t : Nat) : board z f m t (-15 - (j : Int) - 1) =
        left z (fun t => z t || (mid z f m t).testBit 0) (j + 1) t := by
      rw [board, ite_eq_left (by omega)]; congr 1; omega
    rw [e0, e0, e1]
    cases j with
    | zero =>
      rw [show board z f m t (-15 - ((0 : Nat) : Int) + 1) = (mid z f m t).testBit 0 by
        rw [board, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl]
      simp only [left, rule]
      cases z (t + 1) <;> cases z t <;> cases (mid z f m t).testBit 0 <;> rfl
    | succ j =>
      rw [show board z f m t (-15 - ((j + 1 : Nat) : Int) + 1) =
          left z (fun t => z t || (mid z f m t).testBit 0) j t by
        rw [board, ite_eq_left (by omega)]; congr 1; omega]
      simp only [left, rule]
      cases left z (fun t => z t || (mid z f m t).testBit 0) (j + 1) (t + 1) <;>
        cases left z (fun t => z t || (mid z f m t).testBit 0) (j + 1) t <;>
        cases left z (fun t => z t || (mid z f m t).testBit 0) j t <;> rfl
  · by_cases h2 : i ≤ 14
    · obtain ⟨j, hj, hj'⟩ : ∃ j : Nat, i = (j : Int) - 14 ∧ j < 29 := ⟨(i + 14).toNat, by omega, by omega⟩
      subst hj
      have e (t : Nat) : board z f m t ((j : Int) - 14) = (mid z f m t).testBit j := by
        rw [board, ite_eq_right h1, ite_eq_left h2]; congr 1; omega
      rw [ite_eq_left h2, e, e, mid, step_bit _ _ _ hj']
      congr 1
      · by_cases h : j = 0
        · subst h; rw [ite_eq_left rfl, board, ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right h, board, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
      · by_cases h : j = 28
        · subst h; rw [ite_eq_left rfl, board, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        · rw [ite_eq_right h, board, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right h2, board, ite_eq_right h1, ite_eq_right h2, board, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega

/-! ### The blocks -/

/-- Inputs for a whole run: block number `k` has the kind `s k`. -/
def word (a : Bool → Nat) (s : Nat → Bool) (t : Nat) : Bool := (a (s (t / 873))).testBit (t % 873)

/-- What is needed at tick `r` of a block of kind `s`, for the cells `a` and `b` of the two rows. -/
def fine (s : Bool) (r a b : Nat) : Bool :=
  a.testBit 14 == col.testBit (r % 291) && b.testBit 14 == col.testBit (r % 291) &&
    ((zs s).testBit r || a.testBit 0 == b.testBit 0) &&
    (r != 582 || a.testBit 13 == !s && b.testBit 13 == s)

/-- Follow both rows from tick `r` for `n` ticks. -/
def check (s : Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, a, b => a == A && b == B
  | n + 1, r, a, b => fine s r a b &&
      check s n (r + 1) (step a ((zs s).testBit r) ((fs s).testBit r)) (step b ((zs s).testBit r) ((gs s).testBit r))

theorem check_all : ∀ s, check s 873 0 A B = true := by decide +kernel

/-- The cells of the first and of the second row. -/
def first (s : Nat → Bool) : Nat → Nat := mid (word zs s) (word fs s) A
def second (s : Nat → Bool) : Nat → Nat := mid (word zs s) (word gs s) B

theorem word_at (a : Bool → Nat) (s : Nat → Bool) (k : Nat) {r : Nat} (hr : r < 873) :
    word a s (873 * k + r) = (a (s k)).testBit r := by
  rw [word, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, Nat.add_zero]

theorem follow (s : Nat → Bool) (k : Nat) : ∀ n r, r + n = 873 →
    check (s k) n r (first s (873 * k + r)) (second s (873 * k + r)) = true →
    (∀ q, r ≤ q → q < 873 → fine (s k) q (first s (873 * k + q)) (second s (873 * k + q)) = true) ∧
      first s (873 * (k + 1)) = A ∧ second s (873 * (k + 1)) = B
  | 0, r, hr, h => by
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    rw [show 873 * k + r = 873 * (k + 1) by omega] at h
    exact ⟨fun q h1 h2 => by omega, h⟩
  | n + 1, r, hr, h => by
    simp only [check, Bool.and_eq_true] at h
    have e1 : first s (873 * k + (r + 1)) = step (first s (873 * k + r)) ((zs (s k)).testBit r) ((fs (s k)).testBit r) := by
      rw [← word_at zs s k (by omega), ← word_at fs s k (by omega)]; rfl
    have e2 : second s (873 * k + (r + 1)) = step (second s (873 * k + r)) ((zs (s k)).testBit r) ((gs (s k)).testBit r) := by
      rw [← word_at zs s k (by omega), ← word_at gs s k (by omega)]; rfl
    have ih := follow s k n (r + 1) (by omega) (by rw [e1, e2]; exact h.2)
    refine ⟨fun q h1 h2 => ?_, ih.2⟩
    by_cases hq : q = r
    · subst hq; exact h.1
    · exact ih.1 q (by omega) h2

theorem start (s : Nat → Bool) : ∀ k, first s (873 * k) = A ∧ second s (873 * k) = B
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => (follow s k 873 0 (by decide) (by
      have := start s k
      rw [Nat.add_zero, this.1, this.2]; exact check_all _)).2

theorem all_fine (s : Nat → Bool) (k : Nat) {r : Nat} (hr : r < 873) :
    fine (s k) r (first s (873 * k + r)) (second s (873 * k + r)) = true :=
  (follow s k 873 0 (by decide) (by
      have := start s k
      rw [Nat.add_zero, this.1, this.2]; exact check_all _)).1 r (Nat.zero_le _) hr

theorem split (t : Nat) : t = 873 * (t / 873) + t % 873 ∧ t % 873 < 873 := by omega

/-! ### The two rows -/

/-- The two rows, for any choice `s` of the kinds of blocks. -/
def rowX (s : Nat → Bool) : Int → Bool := board (word zs s) (word fs s) A 0
def rowY (s : Nat → Bool) : Int → Bool := board (word zs s) (word gs s) B 0

theorem evolX (s : Nat → Bool) (t : Nat) (i : Int) : near 14 (rowX s) t i = board (word zs s) (word fs s) A t i :=
  near_eq (board_rule _ _ _) t i
theorem evolY (s : Nat → Bool) (t : Nat) (i : Int) : near 14 (rowY s) t i = board (word zs s) (word gs s) B t i :=
  near_eq (board_rule _ _ _) t i

/-- The two rows are equal left of cell `-14`. -/
theorem same_left (s : Nat → Bool) (p : Int) (hp : p < -14) : rowX s p = rowY s p := by
  have h : (fun t => word zs s t || (first s t).testBit 0) = fun t => word zs s t || (second s t).testBit 0 := by
    funext t
    obtain ⟨e, hr⟩ := split t
    have f := all_fine s (t / 873) hr
    simp only [fine, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at f
    rw [← e] at f
    rcases f.1.2 with h | h
    · rw [show word zs s t = true from h]; rfl
    · rw [h]
  rw [rowX, rowY, board, board, ite_eq_left hp, ite_eq_left hp]
  exact congrArg (fun h => left (word zs s) h (-15 - p).toNat 0) h

/-- Column `0` of both rows is the repeating column. -/
theorem column_zero (s : Nat → Bool) (t : Nat) :
    near 14 (rowX s) t 0 = col.testBit (t % 291) ∧ near 14 (rowY s) t 0 = col.testBit (t % 291) := by
  obtain ⟨e, hr⟩ := split t
  have f := all_fine s (t / 873) hr
  simp only [fine, Bool.and_eq_true, beq_iff_eq] at f
  rw [← e, show t % 873 % 291 = t % 291 by omega] at f
  rw [evolX, evolY]
  exact ⟨f.1.1.1, f.1.1.2⟩

/-- At tick `582` of block `k` column `-1` shows the kind of the block: `!s k` in the first row, `s k` in the second. -/
theorem column_left (s : Nat → Bool) (k : Nat) :
    near 14 (rowX s) (873 * k + 582) (-1) = !s k ∧ near 14 (rowY s) (873 * k + 582) (-1) = s k := by
  have f := all_fine s k (r := 582) (by decide)
  simp only [fine, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_self_eq_false, Bool.false_eq_true, false_or] at f
  rw [evolX, evolY]
  exact f.2

/-- **Free choice.** For every sequence `s` there are two rows of `near 14` that are equal left of cell `-14`, have the
same column `0` of period 291, and whose columns `-1` at the ticks `873 k + 582` are `!s k` and `s k`. -/
theorem free_choice (s : Nat → Bool) : ∃ x y : Int → Bool, (∀ p, p < -14 → x p = y p) ∧
    (∀ t, near 14 x t 0 = near 14 y t 0) ∧ (∀ t, near 14 x (t + 291) 0 = near 14 x t 0) ∧
    ∀ k, near 14 x (873 * k + 582) (-1) = (!s k) ∧ near 14 y (873 * k + 582) (-1) = s k :=
  ⟨rowX s, rowY s, same_left s, fun t => by rw [(column_zero s t).1, (column_zero s t).2],
    fun t => by rw [(column_zero s _).1, (column_zero s _).1, Nat.add_mod_right], column_left s⟩

/-- **Rule 30 up to cell `14` is not tail rigid.** -/
theorem near_not_tailRigid : ¬ TailRigid (near 14) := by
  intro h
  obtain ⟨x, y, far, same, per, show_⟩ := free_choice fun k => r90Cell k (-1)
  have never {f : Nat → Bool} (b : Bool) (hf : ∀ k, f (873 * k + 582) = xor b (r90Cell k (-1))) : ¬ EventuallyPeriodic f := by
    rintro ⟨T, p, hp, e⟩
    refine r90_side_not_periodic ⟨T, p, hp, fun k hk => ?_⟩
    have many : ∀ n, f (873 * k + 582 + n * p) = f (873 * k + 582) := by
      intro n
      induction n with
      | zero => rw [Nat.zero_mul, Nat.add_zero]
      | succ n ih => rw [Nat.succ_mul n p, ← Nat.add_assoc, e _ (by omega), ih]
    have m := many 873
    rw [show 873 * k + 582 + 873 * p = 873 * (k + p) + 582 by rw [Nat.mul_add]; omega, hf, hf] at m
    revert m
    show _ → r90Cell (k + p) (-1) = r90Cell k (-1)
    cases b <;> cases r90Cell (k + p) (-1) <;> cases r90Cell k (-1) <;> decide
  rcases h x y ⟨-14, far⟩ same ⟨291, by decide, per⟩ with ⟨T, e⟩ | e | e
  · have := e (873 * T + 582) (by omega)
    rw [(show_ T).1, (show_ T).2] at this
    revert this
    cases r90Cell T (-1) <;> decide
  · exact never true (fun k => by rw [(show_ k).1]; cases r90Cell k (-1) <;> rfl) e
  · exact never false (fun k => by rw [(show_ k).2]; cases r90Cell k (-1) <;> rfl) e

end Ruliology.CellularAutomata.Rule30TailRigidityLimits
