module

public import Ruliology.CellularAutomata.Rule30SpecialBlock

/-!
# One cell with its own rule in a Rule 90 world: which columns repeat

Every cell follows Rule 90, except the cell `0`, which follows a rule `f` of itself and its two neighbors (`Single f`, `run f r`). The first row has finitely many black cells. It
is not Rule 30, and nothing here decides Problem 1.

* `periodic_iff_two`, `periodic_iff_two_run`: **for each of the 256 rules `f`** the column `0` is eventually periodic if and only if it has period `2` from some tick on.
* `constant_or_alternating`: so an eventually periodic column `0` has one color from some tick on, or it alternates.
* `periodic_iff_mirror`, `rule30_periodic_iff`: **for `f` = Rule 30** the column `0` is eventually periodic if and only if the first row is its own mirror image. Then it is white
  from some tick on (`white_of_mirror`).
* `finite_needed`: with infinitely many black cells the last statement is false. There is a row, white left of `0` and not its own mirror image, whose column `0` is white from
  tick `4` on.

For two neighboring cells with a joint rule the first statement is false: there the periods are unlimited (`Rule30SpecialBlock.unlimited`).

With Rule 30 at the cells `0` and `1` and a white left half no right half makes a column `0` repeat that is black at some tick (`Rule30NinetyWest.white_or_not_periodic`). With
Rule 30 at `-1`, `0`, `1` and an infinite first row the period `1536` occurs (`Rule30ThreeRepeats`).

**Method.**
1. The xor of the left side and the mirrored right side follows Rule 90, and the cell `0` has no influence on it (`diff_west`). So from the tick `2^k` on, until shortly before
   `2^(k+1)`, it is white next to the cell `0` (`diff_gap`).
2. Let the column repeat the word `w`. Then `w (a+1) = f l (w a) l`, where `l` is the echo of the word at the delays `1, 3, 7, …, 2^k - 1`, for every late `k` (`folded`, one cell
   in `Rule30SpecialBlock.fits_of_repeat`). From `k` to `k+1` the echo gets one more copy of
   the word. At a tick whose color makes `f l _ l` depend on `l`, this copy has to be white (`quiet`).
3. If this holds at the white ticks, they are invariant under the shifts `1 - 2^k`, hence under the shift by `1`, and the word has one color. If it holds at the black ticks only,
   the next color after a white tick is fixed. If it is white, the word has one color. If it is black, the black ticks are invariant under the shift `2 - 2^k`, and the tick before a
   black one is white: the word alternates. If the echo has no influence at all, the next color depends on the color only.
4. For Rule 30 the column shows the difference of the two sides after each white tick (`after_white`), and it is not black from some tick on (`not_black`). So a column that repeats
   is white in a long gap, hence for ever. Then the difference is white from there on, and, backwards, in the first row (`mirror_of_white`).

**Limits.** One special cell, and finitely many black cells.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SpecialCell

open Rule30Jen (rule EventuallyPeriodic)
open Rule30NinetyWest (echo left_echo outside L per_mul exists_word)
open Rule30SpecialBlock (Block fits_of_repeat)

/-- Rule `f` at the cell `0`, Rule 90 at every other cell -/
structure Single (f : Bool → Bool → Bool → Bool) (x : Nat → Int → Bool) : Prop where
  ninety : ∀ t p, p ≠ 0 → x (t+1) p = xor (x t (p-1)) (x t (p+1))
  zero : ∀ t, x (t+1) 0 = f (x t (-1)) (x t 0) (x t 1)

variable {f : Bool → Bool → Bool → Bool} {x : Nat → Int → Bool} {M : Nat}

/-! ### The difference of the two sides, and its long gaps -/

/-- where the left side and the mirrored right side differ -/
def diff (x : Nat → Int → Bool) (t : Nat) (p : Int) : Bool := xor (x t (-p)) (x t p)

theorem diff_zero (t : Nat) : diff x t 0 = false := by simp [diff]

/-- The difference follows Rule 90, and the cell `0` has no influence on it. -/
theorem diff_west (m : Single f x) (t : Nat) (p : Int) (h : p < 0) : diff x (t+1) p = xor (diff x t (p-1)) (diff x t (p+1)) := by
  unfold diff
  rw [m.ninety t p (by omega), m.ninety t (-p) (by omega), show -p - 1 = -(p+1) by omega, show -p + 1 = -(p-1) by omega]
  cases x t (-(p+1)) <;> cases x t (-(p-1)) <;> cases x t (p-1) <;> cases x t (p+1) <;> rfl

theorem echo_white {h : Nat → Bool} (z : ∀ t, h t = false) (k t : Nat) : echo h k t = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [echo, ih, z]; rfl

theorem diff_white (fin : ∀ p : Int, (M:Int) < p.natAbs → x 0 p = false) (p : Int) (h : p < -(M:Int)) : diff x 0 p = false := by
  unfold diff; rw [fin _ (by omega), fin _ (by omega)]; rfl

/-- **Long gaps.** The difference at `-1` is white from `2^k` to `2^(k+1)`, except for the last ticks. -/
theorem diff_gap (m : Single f x) (fin : ∀ p : Int, (M:Int) < p.natAbs → x 0 p = false) {k t : Nat} (lo : 2^k ≤ t+1) (hi : t+1+M < 2^(k+1)) :
    diff x t (-1) = false := by
  rw [left_echo (diff_west m) (diff_white fin) lo hi]
  exact echo_white diff_zero k t

/-! ### Words -/

variable {w : Int → Bool} {P : Nat}

/-- A color class that is mapped into itself by a shift is invariant under it. -/
theorem invariant (per : ∀ a, w (a+P) = w a) (hP : 0 < P) {v : Bool} {h : Int} (c : ∀ a, w a = v → w (a+h) = v) (a : Int) : w (a+h) = w a := by
  have many : ∀ (n : Nat) a, w a = v → w (a + h*n) = v := by
    intro n; induction n with
    | zero => intro a e; simpa using e
    | succ n ih => intro a e; rw [show a + h*((n+1:Nat):Int) = a + h*n + h by rw [Int.natCast_succ, Int.mul_add]; omega]; exact c _ (ih a e)
  have back : w (a+h) = v → w a = v := fun e => by
    have := many (P-1) _ e
    rwa [show a + h + h*((P-1:Nat):Int) = a + P*h by
      rw [show ((P-1:Nat):Int) = (P:Int) - 1 by omega, Int.mul_sub, Int.mul_comm h P]; omega, per_mul per] at this
  have forth := c a
  revert back forth
  cases w (a+h) <;> cases w a <;> cases v <;> simp

/-- One special cell is a block of one cell. -/
theorem block (m : Single f x) : Block 0 (fun l s r _ => f l (s 0) r) x where
  ninety t p h := m.ninety t p (by omega)
  inside t i hi := by obtain rfl : i = 0 := by omega
                      simpa using m.zero t

/-- **The word obeys the folded rule.** The echo `l` of the word is the color of both neighbors, for every late `k`. -/
theorem folded (m : Single f x) (fin : ∀ p : Int, (M:Int) < p.natAbs → x 0 p = false) (hP : 0 < P) (per : ∀ a, w (a+P) = w a) {T : Nat}
    (h : ∀ t : Nat, T ≤ t → x t 0 = w t) {k : Nat} (hk : T + P + M + 2 ≤ k) (a : Int) : w (a+1) = f (L w k a) (w a) (L w k a) := by
  have := fits_of_repeat (w := fun a _ => w a) (block m) (fun p h => fin p (by omega)) hP (fun a _ => per a)
    (fun t ht i hi => by obtain rfl : i = 0 := by omega
                         exact h t ht) hk a 0 (Nat.le_refl _)
  simpa using this

/-- **The new copy is white where the echo matters.** -/
theorem quiet {k0 : Nat} (fold : ∀ k, k0 ≤ k → ∀ a, w (a+1) = f (L w k a) (w a) (L w k a)) {v : Bool} (s : f true v true ≠ f false v false)
    {k : Nat} (hk : k0 ≤ k) {a : Int} (e : w a = v) : w (a + (1 - 2^(k+1))) = false := by
  have one := fold k hk a
  have two := fold (k+1) (by omega) a
  rw [show a + (1 - 2^(k+1)) = a + 1 - 2^(k+1) by omega]
  rw [one, e, L] at two
  cases c : w (a + 1 - 2^(k+1))
  · rfl
  · rw [c, Bool.xor_true] at two
    cases l : L w k a <;> rw [l] at two
    · exact absurd two.symm s
    · exact absurd two s

/-- Only the periods `1` and `2`. -/
theorem word_two (hP : 0 < P) (per : ∀ a, w (a+P) = w a) {k0 : Nat} (fold : ∀ k, k0 ≤ k → ∀ a, w (a+1) = f (L w k a) (w a) (L w k a)) (a : Int) :
    w (a+2) = w a := by
  by_cases s0 : f true false true = f false false false
  · -- after a white tick the next color is `u`
    have after : ∀ a, w a = false → w (a+1) = f false false false := fun a e => by
      rw [fold k0 (Nat.le_refl _) a, e]; cases L w k0 a
      · rfl
      · exact s0
    by_cases s1 : f true true true = f false true false
    · -- the echo has no influence
      have next : ∀ a, w (a+1) = f false (w a) false := fun a => by
        cases e : w a
        · exact after a e
        · rw [fold k0 (Nat.le_refl _) a, e]; cases L w k0 a
          · rfl
          · exact s1
      have three : ∀ a, w (a+3) = w (a+1) := fun a => by
        rw [show a + 3 = a + 1 + 1 + 1 by omega, next (a+1+1), next (a+1), next a]
        cases w a <;> cases u : f false false false <;> cases v : f false true false <;> simp [u, v]
      have := three (a-1)
      rwa [show a - 1 + 3 = a + 2 by omega, show a - 1 + 1 = a by omega] at this
    · have q := fun (a : Int) (e : w a = true) => quiet fold s1 (Nat.le_refl k0) e
      cases u : f false false false
      · -- white stays white
        have i := invariant per hP (v := false) (h := 1) fun a e => by rw [after a e, u]
        rw [show a + 2 = a + 1 + 1 by omega, i, i]
      · -- white is followed by black, and black by white
        have i := invariant per hP (v := true) (h := 2 - 2^(k0+1)) fun a e => by
          rw [show a + (2 - 2^(k0+1)) = a + (1 - 2^(k0+1)) + 1 by omega, after _ (q a e), u]
        have before : ∀ a, w a = true → w (a-1) = false := fun a e => by
          have b := i (a - (2 - 2^(k0+1)))
          rw [Int.sub_add_cancel, e] at b
          have := q _ b.symm
          rwa [show a - (2 - 2^(k0+1)) + (1 - 2^(k0+1)) = a - 1 by omega] at this
        have turn : ∀ a, w (a+1) = !w a := fun a => by
          cases e : w a
          · rw [after a e, u]; rfl
          · cases e' : w (a+1)
            · rfl
            · have := before _ e'; rw [Int.add_sub_cancel, e] at this; cases this
        rw [show a + 2 = a + 1 + 1 by omega, turn, turn, Bool.not_not]
  · -- the white ticks are invariant under the shifts `1 - 2^k`
    have i := fun (k : Nat) (hk : k0 ≤ k) => invariant per hP (v := false) fun a e => quiet fold s0 hk e
    have one : ∀ a, w (a+1) = w a := fun a => by
      have a1 := i k0 (Nat.le_refl _)
      have a2 := i (k0+1) (by omega)
      have p : (2:Int)^(k0+1+1) = 2*2^(k0+1) := by rw [Int.pow_succ]; omega
      -- `1 - 2^(k0+1)` twice is `1 - 2^(k0+2)` and one more step
      have b := a2 (a + 1)
      rw [show a + 1 + (1 - 2^(k0+1+1)) = a + (1 - 2^(k0+1)) + (1 - 2^(k0+1)) by omega, a1, a1] at b
      exact b.symm
    rw [show a + 2 = a + 1 + 1 by omega, one, one]

/-! ### Any rule: only the periods 1 and 2 -/

/-- **One cell with any rule, Rule 90 at every other cell, finitely many black cells at the start: the cell is eventually periodic exactly if it has period `2` from some tick
on.** -/
theorem periodic_iff_two (m : Single f x) (fin : ∀ p : Int, (M:Int) < p.natAbs → x 0 p = false) :
    EventuallyPeriodic (fun t => x t 0) ↔ ∃ T, ∀ t, T ≤ t → x (t+2) 0 = x t 0 := by
  constructor
  · rintro ⟨T, P, hP, per'⟩
    obtain ⟨w, per, h⟩ := exists_word (x := x) hP per'
    refine ⟨T, fun t ht => ?_⟩
    rw [h _ (by omega), h _ ht]
    exact word_two hP per (k0 := T + P + M + 2) (fun k hk a => folded m fin hP per h hk a) t
  · rintro ⟨T, h⟩
    exact ⟨T, 2, by decide, h⟩

/-- **One color, or alternating.** -/
theorem constant_or_alternating (m : Single f x) (fin : ∀ p : Int, (M:Int) < p.natAbs → x 0 p = false) (h : EventuallyPeriodic fun t => x t 0) :
    ∃ T, (∀ t, T ≤ t → x (t+1) 0 = x t 0) ∨ (∀ t, T ≤ t → x (t+1) 0 = !x t 0) := by
  obtain ⟨T, h⟩ := (periodic_iff_two m fin).1 h
  have go : ∀ v, x (T+1) 0 = xor v (x T 0) → ∀ n, x (T+n+1) 0 = xor v (x (T+n) 0) := fun v e n => by
    induction n with
    | zero => exact e
    | succ n ih =>
      rw [show T + (n+1) + 1 = T + n + 2 by omega, h _ (by omega), ← Nat.add_assoc, ih]
      cases v <;> cases x (T+n) 0 <;> rfl
  have shift : ∀ v, x (T+1) 0 = xor v (x T 0) → ∀ t, T ≤ t → x (t+1) 0 = xor v (x t 0) := fun v e t ht => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact go v e n
  refine ⟨T, ?_⟩
  by_cases e : x (T+1) 0 = x T 0
  · exact Or.inl fun t ht => by simpa using shift false (by simpa using e) t ht
  · exact Or.inr fun t ht => by simpa using shift true (by revert e; cases x (T+1) 0 <;> cases x T 0 <;> decide) t ht

/-! ### The machine, from its first row -/

/-- the machine with Rule `f` at the cell `0`, from the first row `r` -/
def run (f : Bool → Bool → Bool → Bool) (r : Int → Bool) : Nat → Int → Bool
  | 0, p => r p
  | t+1, p => if p = 0 then f (run f r t (-1)) (run f r t 0) (run f r t 1) else xor (run f r t (p-1)) (run f r t (p+1))

theorem run_single (f : Bool → Bool → Bool → Bool) (r : Int → Bool) : Single f (run f r) where
  ninety t p h := by rw [run, ite_eq_right h]
  zero t := by rw [run, ite_eq_left rfl]

/-- **For all 256 rules and every first row with finitely many black cells.** -/
theorem periodic_iff_two_run (f : Bool → Bool → Bool → Bool) (r : Int → Bool) (fin : ∃ M : Nat, ∀ p : Int, (M:Int) < p.natAbs → r p = false) :
    EventuallyPeriodic (fun t => run f r t 0) ↔ ∃ T, ∀ t, T ≤ t → run f r (t+2) 0 = run f r t 0 :=
  let ⟨_, h⟩ := fin
  periodic_iff_two (run_single f r) h

/-! ### Rule 30: exactly the mirror images repeat -/

theorem zero30 (m : Single rule x) (t : Nat) : x (t+1) 0 = xor (x t (-1)) (x t 0 || x t 1) := m.zero t

/-- After a white center tick the center shows the difference at `-1`. -/
theorem after_white (m : Single rule x) {t : Nat} (h : x t 0 = false) : x (t+1) 0 = diff x t (-1) := by
  rw [zero30 m, h, diff, Bool.false_or, Bool.xor_comm]; rfl

theorem after_black (m : Single rule x) {t : Nat} (h : x t 0 = true) : x (t+1) 0 = !x t (-1) := by
  rw [zero30 m, h]; simp

/-- **It never ends.** If the difference at `-1` is white from some tick on, the start is its own mirror image. -/
theorem mirror_of_white (m : Single rule x) (fin : ∀ p : Int, (M:Int) < p.natAbs → x 0 p = false) {T : Nat}
    (h : ∀ t, T ≤ t → diff x t (-1) = false) : ∀ i : Nat, diff x 0 (-(i:Int)) = false := by
  -- row `T` is white
  have row : ∀ i : Nat, ∀ t, T ≤ t → diff x t (-(i:Int)) = false ∧ diff x t (-((i+1:Nat):Int)) = false := by
    intro i; induction i with
    | zero => exact fun t ht => ⟨diff_zero t, h t ht⟩
    | succ i ih =>
      refine fun t ht => ⟨(ih t ht).2, ?_⟩
      have e := diff_west m t (-((i+1:Nat):Int)) (by omega)
      rw [(ih (t+1) (by omega)).2, show -((i+1:Nat):Int) + 1 = -(i:Int) by omega, (ih t ht).1, show -((i+1:Nat):Int) - 1 = -((i+1+1:Nat):Int) by omega] at e
      simpa using e.symm
  -- and so is every row before it
  have back : ∀ t, (∀ i : Nat, diff x (t+1) (-(i:Int)) = false) → ∀ i : Nat, diff x t (-(i:Int)) = false := by
    intro t w
    have two : ∀ i : Nat, diff x t (-(i:Int)) = diff x t (-((i+2:Nat):Int)) := fun i => by
      have e := diff_west m t (-((i+1:Nat):Int)) (by omega)
      rw [w, show -((i+1:Nat):Int) + 1 = -(i:Int) by omega, show -((i+1:Nat):Int) - 1 = -((i+2:Nat):Int) by omega] at e
      revert e; cases diff x t (-(i:Int)) <;> cases diff x t (-((i+2:Nat):Int)) <;> decide
    have far : ∀ n i : Nat, diff x t (-(i:Int)) = diff x t (-((i+2*n:Nat):Int)) := fun n => by
      induction n with
      | zero => exact fun i => rfl
      | succ n ih => exact fun i => by rw [ih, two, show i + 2*n + 2 = i + 2*(n+1) by omega]
    intro i
    rw [far (t+M+1) i]
    exact outside (diff_west m) (diff_white fin) t _ (by omega)
  have all : ∀ n t, t + n = T → ∀ i : Nat, diff x t (-(i:Int)) = false := by
    intro n; induction n with
    | zero => exact fun t ht i => (row i t (by omega)).1
    | succ n ih => exact fun t ht => back t (ih (t+1) (by omega))
  exact all T 0 (by omega)

/-! ### The center is not black for ever -/

theorem echo_black {f : Nat → Bool} {T t : Nat} (h : ∀ s, T ≤ s → f s = true) (k : Nat) (hk : 2^k + T ≤ t+1) : echo f k t = decide (k % 2 = 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    rw [echo, ih (by omega), h _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one k with u | u <;> simp [u, show (k+1) % 2 = 1 - k % 2 by omega]

theorem not_black (m : Single rule x) (fin : ∀ p : Int, (M:Int) < p.natAbs → x 0 p = false) (T : Nat) : ∃ t, T ≤ t ∧ x t 0 = false := by
  refine Classical.byContradiction fun no => ?_
  have black : ∀ t, T ≤ t → x t 0 = true := fun t ht => by
    cases e : x t 0
    · exact absurd ⟨t, ht, e⟩ no
    · rfl
  -- an odd level, far out
  let k := 2*(T+M+1) + 1
  have big : T + M + 1 < 2^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
  let t := 2^k + T
  have l : x t (-1) = true := by
    have e := left_echo (x := x) (M := M) (fun t p h => m.ninety t p (by omega)) (fun p h => fin p (by omega)) (k := k) (t := t) (by omega) (by omega)
    rw [e, echo_black black k (by omega)]
    exact decide_eq_true (by omega)
  have n := black (t+1) (by omega)
  rw [after_black m (black t (by omega)), l] at n
  cases n

/-- From a mirror image the center becomes white and stays white. -/
theorem white_of_mirror (m : Single rule x) (fin : ∀ p : Int, (M:Int) < p.natAbs → x 0 p = false) (mirror : ∀ p, x 0 (-p) = x 0 p) :
    ∃ T, ∀ t, T ≤ t → x t 0 = false := by
  have zero : ∀ t p, p ≤ 0 → diff x t p = false := by
    intro t; induction t with
    | zero => intro p _; unfold diff; rw [mirror, Bool.xor_self]
    | succ t ih =>
      intro p hp
      rcases Int.lt_or_eq_of_le hp with h | h
      · rw [diff_west m t p h, ih _ (by omega), ih _ (by omega)]; rfl
      · rw [h]; exact diff_zero _
  obtain ⟨T, _, hT⟩ := not_black m fin 0
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n with
  | zero => exact hT
  | succ n ih => rw [← Nat.add_assoc, after_white m ih]; exact zero _ _ (by decide)

/-- **One Rule 30 cell, finitely many black cells at the start: the center is eventually periodic exactly if the start is its own mirror image.** -/
theorem periodic_iff_mirror (m : Single rule x) (fin : ∀ p : Int, (M:Int) < p.natAbs → x 0 p = false) :
    EventuallyPeriodic (fun t => x t 0) ↔ ∀ p, x 0 (-p) = x 0 p := by
  constructor
  · rintro ⟨T, P, hP, per'⟩
    have per : ∀ t, T ≤ t → x (t+P) 0 = x t 0 := per'
    obtain ⟨s, hs, ws⟩ := not_black m fin T
    -- the gap of a late level
    let k := s + 2*P + M + 2
    have big : k < 2^k := Nat.lt_two_pow_self
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    have mul : ∀ j t, T ≤ t → x (t + P*j) 0 = x t 0 := fun j => by
      induction j with
      | zero => exact fun t _ => rfl
      | succ j ih => exact fun t ht => by rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih t ht]
    have bound : 2^k ≤ P*2^k := Nat.le_mul_of_pos_left _ hP
    -- a white tick `a` at the beginning of the gap
    obtain ⟨a, ha, ha', wa⟩ : ∃ a, 2^k ≤ a ∧ a < 2^k + P ∧ x a 0 = false := by
      have dm := Nat.div_add_mod (2^k - s + (P-1)) P
      have lt := Nat.mod_lt (2^k - s + (P-1)) hP
      exact ⟨s + P*((2^k - s + (P-1))/P), by omega, by omega, by rw [mul _ s hs]; exact ws⟩
    have one : ∀ j, j ≤ P → x (a+j) 0 = false := fun j => by
      induction j with
      | zero => exact fun _ => wa
      | succ j ih =>
        intro hj
        rw [← Nat.add_assoc, after_white m (ih (by omega))]
        exact diff_gap m fin (k := k) (by omega) (by omega)
    have white : ∀ t, a ≤ t → x t 0 = false := fun t ht => by
      have dm := Nat.div_add_mod (t-a) P
      have lt := Nat.mod_lt (t-a) hP
      rw [show t = a + (t-a) % P + P*((t-a)/P) by omega, mul _ _ (by omega)]
      exact one _ (by omega)
    have w := mirror_of_white m fin (T := a) fun t ht => by rw [← after_white m (white t ht)]; exact white _ (by omega)
    intro p
    have h := w p.natAbs
    unfold diff at h
    rcases Int.natAbs_eq p with e | e
    · rw [← e, Int.neg_neg] at h
      revert h; cases x 0 p <;> cases x 0 (-p) <;> decide
    · rw [show -(p.natAbs:Int) = p by omega] at h
      revert h; cases x 0 p <;> cases x 0 (-p) <;> decide
  · intro mirror
    obtain ⟨T, h⟩ := white_of_mirror m fin mirror
    exact ⟨T, 1, by decide, fun t ht => (h (t+1) (by omega)).trans (h t ht).symm⟩

/-- **For every first row with finitely many black cells** the center of this machine is eventually periodic if and only if the row is its own mirror image.
Then the center is white from some tick on. -/
theorem rule30_periodic_iff (r : Int → Bool) (fin : ∃ M : Nat, ∀ p : Int, (M:Int) < p.natAbs → r p = false) :
    (EventuallyPeriodic (fun t => run rule r t 0) ↔ ∀ p, r (-p) = r p) ∧ ((∀ p, r (-p) = r p) → ∃ T, ∀ t, T ≤ t → run rule r t 0 = false) := by
  obtain ⟨M, h⟩ := fin
  exact ⟨periodic_iff_mirror (run_single rule r) h, white_of_mirror (run_single rule r) h⟩

/-! ### Finitely many black cells are needed -/

/-- the center of the example: black at the ticks `0`, `1`, `3` only -/
def few (t : Nat) : Bool := decide (t = 0 ∨ t = 1 ∨ t = 3)

/-- the white left half under Rule 90, beside `few` -/
def beside : Nat → Nat → Bool
  | t, 0 => few t
  | 0, _+1 => false
  | t+1, i+1 => xor (beside t (i+2)) (beside t i)

/-- the columns `0, 1, 2, …`: column `1` is chosen so that the center is `few`, the others follow from Rule 90 -/
def solved : Nat → Nat → Bool
  | 0, t => few t
  | 1, t => if few t then false else xor (beside t 1) (few (t+1))
  | n+2, t => xor (solved (n+1) (t+1)) (solved n t)

def sample (t : Nat) (p : Int) : Bool := if p < 0 then beside t p.natAbs else solved p.toNat t

/-- **With infinitely many black cells the theorem is false.** There is a start, white left of `0` and not its own mirror image, whose center is white from tick `4` on. -/
theorem finite_needed : ∃ x : Nat → Int → Bool, Single rule x ∧ (∀ p, p < 0 → x 0 p = false) ∧ (∃ p, x 0 (-p) ≠ x 0 p) ∧ ∀ t, 4 ≤ t → x t 0 = false := by
  have neg : ∀ t (i : Nat), sample t (-((i+1:Nat):Int)) = beside t (i+1) := fun t i => by
    unfold sample; rw [ite_eq_left (by omega), show (-((i+1:Nat):Int)).natAbs = i+1 by omega]
  have pos : ∀ t (i : Nat), sample t (i:Int) = solved i t := fun t i => by
    unfold sample; rw [ite_eq_right (by omega), Int.toNat_natCast]
  refine ⟨sample, ⟨fun t p h => ?_, fun t => ?_⟩, fun p h => ?_, ⟨3, by decide⟩, fun t h => ?_⟩
  · rcases Int.lt_or_gt_of_ne h with l | g
    · obtain ⟨i, rfl⟩ : ∃ i : Nat, p = -((i+1:Nat):Int) := ⟨p.natAbs - 1, by omega⟩
      rw [neg, show -((i+1:Nat):Int) - 1 = -((i+1+1:Nat):Int) by omega, neg, show -((i+1:Nat):Int) + 1 = -(i:Int) by omega]
      cases i with
      | zero => exact (congrArg (xor (beside t 2)) (show beside t 0 = solved 0 t by cases t <;> rfl)).trans (by rw [← pos]; rfl)
      | succ i => rw [neg]; rfl
    · obtain ⟨i, rfl⟩ : ∃ i : Nat, p = ((i+1:Nat):Int) := ⟨p.natAbs - 1, by omega⟩
      rw [pos, show ((i+1:Nat):Int) - 1 = (i:Int) by omega, pos, show ((i+1:Nat):Int) + 1 = ((i+2:Nat):Int) by omega, pos]
      show _ = xor (solved i t) (xor (solved (i+1) (t+1)) (solved i t))
      cases solved i t <;> cases solved (i+1) (t+1) <;> rfl
  · have a := neg t 0
    have b := pos t 1
    have c := pos t 0
    have d := pos (t+1) 0
    simp only [Int.natCast_zero, Int.natCast_one, Nat.zero_add] at a b c d
    rw [a, b, c, d]
    show few (t+1) = xor (beside t 1) (few t || if few t then false else xor (beside t 1) (few (t+1)))
    by_cases q : t = 0 ∨ t = 1 ∨ t = 3
    · rcases q with rfl | rfl | rfl <;> decide
    · rw [show few t = false from decide_eq_false q]
      cases beside t 1 <;> cases few (t+1) <;> rfl
  · obtain ⟨i, rfl⟩ : ∃ i : Nat, p = -((i+1:Nat):Int) := ⟨p.natAbs - 1, by omega⟩
    rw [neg]; rfl
  · exact decide_eq_false (by omega)

end Ruliology.CellularAutomata.Rule30SpecialCell
