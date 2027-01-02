module

public import Ruliology.CellularAutomata.Rule30CheckerboardLock

/-!
# How fast the checkerboard can advance

A row that is the checkerboard to the left has a front: the first pair of cells, counted from an
even cell, that is not white, black. One tick moves the front 0, 2 or 4 cells to the right, whatever
stands there. `Rule30CheckerboardLock` describes the locked fronts, which have moved four cells at
every tick of their past. This module bounds all others.

* `unlocked_front`: a front that is not locked stays so, and moves at most `2 t + 4` cells in `t`
  ticks.
* `two_speeds`: so a front is locked for ever and moves four cells a tick, or it is locked for `s`
  ticks and then moves at most `2 t + 4` cells in any `t` ticks.
* `lock_of_cleared`: `2 t + 6` clean cells after `t` ticks show that the front was locked at the
  start. For `t = 3` this is the three-step theorem of `Rule30CheckerboardDynamics`.
* `attained`: one finite change of the checkerboard is at `2 t + 4` at `t = 2, 6, 10, …, 42`.
* `beside_black`: the same bound to the right of a column, as long as the column stays black.

`Rule30WallPotential` bounds the speed from below, by 13/54 of a cell a tick on average.

The proof is a credit on three words. A front moves four cells exactly when its row begins `10001`.
Two such moves in a row need a locked word or `1000111011`, and a front that rests and then shows
`1000111011` stood on `0000010001`. The credit is 4 on `1000111011`, 2 on every other word that
begins `10001`, 2 on `0000010001` and 0 on the rest. What a tick gains over two cells is taken from
the credit.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CheckerboardFronts

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30CheckerboardLock

/-! ### Fronts -/

/-- The row `y` is the checkerboard left of the even cell `q`, and not on the pair `q, q + 1`. -/
def FrontAt (y : Int → Bool) (q : Int) : Prop :=
  q % 2 = 0 ∧ (∀ i, i < q → y i = cb i) ∧ ¬ (y q = false ∧ y (q + 1) = true)

private theorem cb_even {q : Int} (h : q % 2 = 0) : cb q = false := by simp [cb, h]
private theorem cb_odd {q : Int} (h : q % 2 = 1) : cb q = true := by simp [cb, h]

/-- A row has at most one front. -/
theorem front_unique {y : Int → Bool} {p q : Int} (f : FrontAt y p) (g : FrontAt y q) : p = q := by
  have no : ∀ {p q : Int}, FrontAt y p → FrontAt y q → ¬ p < q := by
    intro p q f g lt
    have := f.1
    have := g.1
    exact f.2.2 ⟨by rw [g.2.1 _ lt, cb_even f.1], by rw [g.2.1 _ (by omega), cb_odd (by omega)]⟩
  have := no f g
  have := no g f
  omega

private theorem clean_two {y : Int → Bool} {q : Int} (ev : q % 2 = 0) (left : ∀ i, i < q → y i = cb i)
    (h : y q = false ∧ y (q + 1) = true) : ∀ i, i < q + 2 → y i = cb i := by
  intro i hi
  obtain lt | rfl | rfl : i < q ∨ i = q ∨ i = q + 1 := by omega
  · exact left i lt
  · rw [h.1, cb_even ev]
  · rw [h.2, cb_odd (by omega)]

/-- A row that is the checkerboard far to the left and differs from it at `i` has a front at or
before `i`. -/
theorem front_exists {y : Int → Bool} {a i : Int} (left : ∀ j, j < a → y j = cb j)
    (h : y i ≠ cb i) : ∃ p, p ≤ i ∧ FrontAt y p := by
  have key : ∀ n : Nat, ∀ a : Int, a % 2 = 0 → i < a + 2 * n → (∀ j, j < a → y j = cb j) →
      ∃ p, p ≤ i ∧ FrontAt y p := by
    intro n
    induction n with
    | zero => intro a _ b l; exact absurd (l i (by omega)) h
    | succ n ih =>
      intro a e b l
      by_cases c : y a = false ∧ y (a + 1) = true
      · exact ih (a + 2) (by omega) (by omega) (clean_two e l c)
      · exact ⟨a, Int.not_lt.mp fun lt => h (l i lt), e, l, c⟩
  exact key ((i - (a - a % 2)).toNat + 1) (a - a % 2) (by omega) (by omega)
    (fun j hj => left j (by omega))

/-- One of the two cells at a front is off the checkerboard. -/
theorem front_off {y : Int → Bool} {q : Int} (f : FrontAt y q) :
    ∃ i, q ≤ i ∧ i < q + 2 ∧ y i ≠ cb i := by
  by_cases a : y q = cb q
  · refine ⟨q + 1, by omega, by omega, fun e => f.2.2 ⟨by rw [a, cb_even f.1], ?_⟩⟩
    rw [e, cb_odd (by have := f.1; omega)]
  · exact ⟨q, by omega, by omega, a⟩

/-- A lock stands at the front. -/
theorem front_of_lock {y : Int → Bool} {L : Int} (l : Lock y L) : FrontAt y L := by
  obtain ⟨clean, off⟩ := lock_front l
  have ev := l.choose_spec.1
  exact ⟨ev, clean, fun n => by rw [n.1, cb_even ev] at off; cases off⟩

/-! ### One tick -/

/-- Four for `1000111011`, two for any other word beginning `10001`, two for `0000010001`, nothing
otherwise. -/
private def word (a b c d e f g h i j : Bool) : Nat :=
  if a && !b && !c && !d && e then (if f && g && !h && i && j then 4 else 2)
  else if !a && !b && !c && !d && !e && f && !g && !h && !i && j then 2 else 0

/-- What a front may still gain on two cells a tick. -/
private def credit (y : Int → Bool) (q : Int) : Nat :=
  word (y q) (y (q + 1)) (y (q + 2)) (y (q + 3)) (y (q + 4)) (y (q + 5)) (y (q + 6)) (y (q + 7))
    (y (q + 8)) (y (q + 9))

private theorem credit_le (y : Int → Bool) (q : Int) : credit y q ≤ 4 := by
  unfold credit word
  repeat' split
  all_goals omega

private theorem rest : ∀ a b c d e f g h i j k : Bool, ¬ (a = false ∧ b = true) →
    ¬ (rule true a b = false ∧ rule a b c = true) →
    word (rule true a b) (rule a b c) (rule b c d) (rule c d e) (rule d e f) (rule e f g)
      (rule f g h) (rule g h i) (rule h i j) (rule i j k) ≤ word a b c d e f g h i j + 2 := by
  decide +kernel

private theorem two : ∀ d e f g h i j k l m : Bool,
    ¬ (rule false false d = false ∧ rule false d e = true) →
    word (rule false false d) (rule false d e) (rule d e f) (rule e f g) (rule f g h) (rule g h i)
      (rule h i j) (rule i j k) (rule j k l) (rule k l m) ≤ word true false false d e f g h i j := by
  decide +kernel

private theorem four : ∀ f g h i j k l m n o : Bool,
    ¬ (f = true ∧ g = true ∧ h = !i ∧ j = false) →
    word (rule false true f) (rule true f g) (rule f g h) (rule g h i) (rule h i j) (rule i j k)
      (rule j k l) (rule k l m) (rule l m n) (rule m n o) + 2 ≤
        word true false false false true f g h i j := by
  decide +kernel

private theorem opens : ∀ a b c : Bool, ¬ (a = false ∧ b = true) → rule true a b = false →
    rule a b c = true → a = true ∧ b = false ∧ c = false := by decide

private theorem opens_more : ∀ d e : Bool, rule false false d = false → rule false d e = true →
    d = false ∧ e = true := by decide

/-- The ten letters of the lock, in raw cells `1000111` `!i` `i` `0`. -/
private theorem lock_iff {y : Int → Bool} {q : Int} (f : FrontAt y q) :
    Lock y q ↔ (y q = true ∧ y (q + 1) = false ∧ y (q + 2) = false ∧ y (q + 3) = false ∧
      y (q + 4) = true) ∧ y (q + 5) = true ∧ y (q + 6) = true ∧ y (q + 7) = !y (q + 8) ∧
      y (q + 9) = false := by
  constructor
  · rintro ⟨a, -, -, w⟩
    have w : ∀ k : Nat, k < 10 → y (q + k) = xor (cb k) (letter a k) := fun k hk => by
      rw [w k hk, cb_even_add q f.1]
    have := And.intro (w 0 (by omega)) (And.intro (w 1 (by omega)) (And.intro (w 2 (by omega))
      (And.intro (w 3 (by omega)) (And.intro (w 4 (by omega)) (And.intro (w 5 (by omega))
      (And.intro (w 6 (by omega)) (And.intro (w 7 (by omega)) (And.intro (w 8 (by omega))
      (w 9 (by omega))))))))))
    cases a <;> simp [cb, letter] at this <;> simp [this]
  · rintro ⟨⟨a, b, c, d, e⟩, g, h, i, j⟩
    refine ⟨y (q + 8), f.1, f.2.1, ?_⟩
    intro k hk
    rw [cb_even_add q f.1]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    all_goals simp [cb, letter, *]

/-- One tick. A front moves 0, 2 or 4 cells, and 4 if it is locked. An unlocked front stays
unlocked, and what it gains on two cells is taken from its credit. -/
private theorem front_step {y z : Int → Bool} (h : PreAll y z) {q : Int} (f : FrontAt y q) :
    ∃ j : Nat, FrontAt z (q + j) ∧ (Lock y q → j = 4) ∧
      (¬ Lock y q → ¬ Lock z (q + j) ∧ credit z (q + j) + j ≤ credit y q + 2) := by
  have still : ∀ j : Nat, FrontAt z (q + j) → ¬ Lock y q → ¬ Lock z (q + j) := by
    intro j _ un l
    have b := lock_pre y z _ (h.pre _) l
    exact un (front_unique (front_of_lock b) f ▸ b)
  have raw := lock_iff f
  obtain ⟨ev, left, mis⟩ := f
  have black : y (q - 1) = true := by rw [left _ (by omega), cb_odd (by omega)]
  have clean : ∀ i, i < q → z i = cb i := by
    intro i hi
    by_cases e : i = q - 1
    · subst e
      rw [h, black, left _ (by omega), cb_even (by omega), cb_odd (by omega)]
      simp [rule]
    · rw [h, left _ (by omega), left _ (by omega), left _ (by omega), cb_fixed]
  have c0 : z q = rule true (y q) (y (q + 1)) := by rw [h, black]
  have c : ∀ k : Int, z (q + k) = rule (y (q + (k - 1))) (y (q + k)) (y (q + (k + 1))) := by
    intro k
    rw [h, show q + k - 1 = q + (k - 1) by omega, show q + k + 1 = q + (k + 1) by omega]
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  have c4 := c 4
  have c5 := c 5
  have c6 := c 6
  have c7 := c 7
  have c8 := c 8
  have c9 := c 9
  have c10 := c 10
  have c11 := c 11
  have c12 := c 12
  have c13 := c 13
  simp only [Int.reduceSub, Int.reduceAdd, Int.add_zero]
    at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  by_cases r0 : z q = false ∧ z (q + 1) = true
  · obtain ⟨ya, yb, yc⟩ := opens _ _ _ mis (c0 ▸ r0.1) (c1 ▸ r0.2)
    rw [yb, yc] at c2
    rw [yc] at c3
    by_cases r2 : z (q + 2) = false ∧ z (q + 3) = true
    · obtain ⟨yd, ye⟩ := opens_more _ _ (c2 ▸ r2.1) (c3 ▸ r2.2)
      have fz : FrontAt z (q + (4 : Nat)) := by
        refine ⟨by omega, ?_, ?_⟩
        · have := clean_two (by omega) (clean_two ev clean r0)
            (by rwa [Int.add_assoc, show (2 : Int) + 1 = 3 from rfl])
          rwa [Int.add_assoc] at this
        · rw [show q + ((4 : Nat) : Int) = q + 4 by omega, c4, yd, ye]
          simp [rule]
      refine ⟨4, fz, fun _ => rfl, fun un => ⟨still 4 fz un, ?_⟩⟩
      have := four _ _ _ _ _ (y (q + 10)) (y (q + 11)) (y (q + 12)) (y (q + 13)) (y (q + 14))
        fun n => un (raw.mpr ⟨⟨ya, yb, yc, yd, ye⟩, n⟩)
      simp only [credit, Int.cast_ofNat_Int, Int.add_assoc, Int.reduceAdd]
      rw [c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ya, yb, yc, yd, ye]
      omega
    · have fz : FrontAt z (q + (2 : Nat)) := by
        refine ⟨by omega, clean_two ev clean r0, ?_⟩
        rwa [show q + ((2 : Nat) : Int) = q + 2 by omega, Int.add_assoc]
      rw [c2, c3] at r2
      refine ⟨2, fz, fun l => absurd ?_ r2, fun un => ⟨still 2 fz un, ?_⟩⟩
      · obtain ⟨⟨-, -, -, d, e⟩, -⟩ := raw.mp l
        rw [d, e]; decide
      have := two _ _ (y (q + 5)) (y (q + 6)) (y (q + 7)) (y (q + 8)) (y (q + 9)) (y (q + 10))
        (y (q + 11)) (y (q + 12)) r2
      simp only [credit, Int.cast_ofNat_Int, Int.add_assoc, Int.reduceAdd]
      rw [c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ya, yb, yc]
      omega
  · have fz : FrontAt z (q + (0 : Nat)) := by
      rw [show q + ((0 : Nat) : Int) = q by omega]
      exact ⟨ev, clean, r0⟩
    rw [c0, c1] at r0
    refine ⟨0, fz, fun l => absurd ?_ r0, fun un => ⟨still 0 fz un, ?_⟩⟩
    · obtain ⟨⟨a, b, c, -, -⟩, -⟩ := raw.mp l
      rw [a, b, c]; decide
    have := rest _ _ _ (y (q + 3)) (y (q + 4)) (y (q + 5)) (y (q + 6)) (y (q + 7)) (y (q + 8))
      (y (q + 9)) (y (q + 10)) mis r0
    rw [show q + ((0 : Nat) : Int) = q by omega]
    simp only [credit]
    rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
    omega

/-! ### Any number of ticks -/

private theorem run_from (x : Int → Bool) {p : Int} (s : Nat) (f : FrontAt (evol x s) p)
    (un : ¬ Lock (evol x s) p) (t : Nat) : ∃ n : Nat, FrontAt (evol x (s + t)) (p + n) ∧
      ¬ Lock (evol x (s + t)) (p + n) ∧
      n + credit (evol x (s + t)) (p + n) ≤ 2 * t + credit (evol x s) p := by
  induction t with
  | zero => exact ⟨0, by simpa using f, by simpa using un, by simp⟩
  | succ t ih =>
    obtain ⟨n, fn, un, le⟩ := ih
    obtain ⟨j, fj, -, go⟩ := front_step (preAll_evol x (s + t)) fn
    obtain ⟨uj, lj⟩ := go un
    refine ⟨n + j, ?_⟩
    rw [show p + ((n + j : Nat) : Int) = p + n + j by omega]
    refine ⟨fj, uj, ?_⟩
    show n + j + credit (evol x (s + t + 1)) (p + n + j) ≤ _
    omega

/-- The speed gap. A front that is not locked at the start is never locked later, and in `t` ticks
it moves at most `2 t + 4` cells, whatever stands to the right. -/
theorem unlocked_front (x : Int → Bool) {p : Int} (f : FrontAt x p) (un : ¬ Lock x p) (t : Nat) :
    ∃ n : Nat, n ≤ 2 * t + 4 ∧ FrontAt (evol x t) (p + n) ∧ ¬ Lock (evol x t) (p + n) := by
  obtain ⟨n, fn, un, le⟩ := run_from x 0 f un t
  rw [Nat.zero_add] at fn un
  have := credit_le (evol x 0) p
  exact ⟨n, by omega, fn, un⟩

/-- Four or two. Either the front at `p` is locked at every tick and moves four cells at each, or
it is locked for `s` ticks, at tick `s` it is not, and from there it moves at most `2 t + 4` cells in
any `t` ticks. -/
theorem two_speeds (x : Int → Bool) {p : Int} (f : FrontAt x p) :
    (∀ t : Nat, Lock (evol x t) (p + 4 * t)) ∨
    ∃ s : Nat, (∀ t : Nat, t < s → Lock (evol x t) (p + 4 * t)) ∧
      ∀ t : Nat, ∃ n : Nat, n ≤ 2 * t + 4 ∧ FrontAt (evol x (s + t)) (p + 4 * s + n) := by
  by_cases ex : ∃ s : Nat, (∀ t : Nat, t < s → Lock (evol x t) (p + 4 * t)) ∧
      ¬ Lock (evol x s) (p + 4 * s)
  · obtain ⟨s, before, un⟩ := ex
    refine Or.inr ⟨s, before, fun t => ?_⟩
    have fs : FrontAt (evol x s) (p + 4 * s) := by
      cases s with
      | zero => rw [show p + 4 * ((0 : Nat) : Int) = p by omega]; exact f
      | succ s =>
        have l := before s (by omega)
        obtain ⟨j, g, four, -⟩ := front_step (preAll_evol x s) (front_of_lock l)
        rw [four l] at g
        rwa [show p + 4 * ((s + 1 : Nat) : Int) = p + 4 * s + (4 : Nat) by omega]
    obtain ⟨n, g, -, le⟩ := run_from x s fs un t
    have := credit_le (evol x s) (p + 4 * s)
    exact ⟨n, by omega, g⟩
  · refine Or.inl fun t => ?_
    induction t using Nat.strongRecOn with
    | ind t ih => exact Classical.byContradiction fun n => ex ⟨t, ih, n⟩

/-- Fast means locked. If a front at `p` has cleared `2 t + 6` cells after `t` ticks, it was locked
at the start. -/
theorem lock_of_cleared (x : Int → Bool) {p : Int} (f : FrontAt x p) (t : Nat)
    (clear : ∀ i, p ≤ i → i < p + 2 * t + 6 → evol x t i = cb i) : Lock x p := by
  refine Classical.byContradiction fun un => ?_
  obtain ⟨n, le, g, -⟩ := unlocked_front x f un t
  obtain ⟨i, l, r, off⟩ := front_off g
  exact off (clear i (by omega) (by omega))

/-- Beside a black column. Let the odd column `c` be black at the ticks before `t`. Put the
checkerboard in place of everything up to `c`, and let that row have an unlocked front at `p > c`.
Then `x` itself shows a cell that is not on the checkerboard among the first `2 t + 6` from `p`. -/
theorem beside_black (x : Int → Bool) {c p : Int} (odd : c % 2 = 1) (t : Nat)
    (black : ∀ s, s < t → evol x s c = true) (lt : c < p)
    (f : FrontAt (fun i => if i ≤ c then cb i else x i) p)
    (un : ¬ Lock (fun i => if i ≤ c then cb i else x i) p) :
    ∃ i, p ≤ i ∧ i < p + 2 * t + 6 ∧ evol x t i ≠ cb i := by
  generalize e : (fun i => if i ≤ c then cb i else x i) = y at f un
  have same : ∀ s, s ≤ t → ∀ i, c < i → evol x s i = evol y s i := by
    intro s
    induction s with
    | zero => intro _ i hi; simp [evol, ← e, show ¬ i ≤ c by omega]
    | succ s ih =>
      intro le i hi
      have all : ∀ j, c ≤ j → evol x s j = evol y s j := by
        intro j hj
        by_cases wall : j = c
        · obtain ⟨n, -, g, -⟩ := unlocked_front y f un s
          rw [wall, black s (by omega), g.2.1 c (by omega), cb_odd odd]
        · exact ih (by omega) j (by omega)
      rw [evol, evol, all _ (by omega), all _ (by omega), all _ (by omega)]
  obtain ⟨n, le, g, -⟩ := unlocked_front y f un t
  obtain ⟨i, l, r, off⟩ := front_off g
  exact ⟨i, by omega, by omega, by rwa [same t (Nat.le_refl t) i (by omega)]⟩

/-! ### The bound is attained -/

/-- The checkerboard, changed at the cells `2 j` where `u` has a binary digit 1 at `j`, and at the
cells `2 j + 1` where `v` has one. -/
private def changed (u v : Nat) (i : Int) : Bool :=
  if i < 0 then cb i
  else if i % 2 = 0 then u.testBit (i / 2).toNat else !v.testBit (i / 2).toNat

private def tick (s : Nat × Nat) : Nat × Nat :=
  (s.2 <<< 1 ^^^ s.2 ^^^ (s.1 &&& s.2), s.1 ^^^ s.2 ^^^ (s.1 >>> 1 &&& s.2))

private theorem changed_even (u v j : Nat) : changed u v (2 * j) = u.testBit j := by
  simp [changed, show ¬ (2 * (j : Int) < 0) by omega, show 2 * (j : Int) / 2 = j by omega]

private theorem changed_odd (u v j : Nat) : changed u v (2 * j + 1) = !v.testBit j := by
  simp [changed, show ¬ (2 * (j : Int) + 1 < 0) by omega,
    show (2 * (j : Int) + 1) / 2 = j by omega, show (2 * (j : Int) + 1) % 2 = 1 by omega]

private theorem changed_left (u v : Nat) {i : Int} (h : i < 0) : changed u v i = cb i := by
  simp [changed, h]

private theorem evol_changed (s : Nat × Nat) :
    ∀ t, evol (changed s.1 s.2) t = changed (Nat.repeat tick t s).1 (Nat.repeat tick t s).2
  | 0 => rfl
  | t + 1 => by
    funext i
    rw [evol, evol_changed s t, Nat.repeat]
    generalize Nat.repeat tick t s = w
    obtain ⟨u, v⟩ := w
    obtain lt | ⟨j, rfl⟩ | ⟨j, rfl⟩ :
        i < 0 ∨ (∃ j : Nat, i = 2 * j) ∨ ∃ j : Nat, i = 2 * j + 1 := by
      by_cases lt : i < 0
      · exact Or.inl lt
      · by_cases e : i % 2 = 0
        · exact Or.inr (Or.inl ⟨(i / 2).toNat, by omega⟩)
        · exact Or.inr (Or.inr ⟨(i / 2).toNat, by omega⟩)
    · rw [changed_left _ _ lt, changed_left _ _ lt, changed_left _ _ (by omega)]
      by_cases e : i = -1
      · subst e; rfl
      · rw [changed_left _ _ (by omega), cb_fixed]
    · rw [changed_even, changed_even, changed_odd]
      cases j with
      | zero =>
        rw [show 2 * ((0 : Nat) : Int) - 1 = -1 by omega, changed_left _ _ (by omega)]
        simp only [tick, rule, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft]
        cases u.testBit 0 <;> cases v.testBit 0 <;> rfl
      | succ j =>
        rw [show 2 * ((j + 1 : Nat) : Int) - 1 = 2 * (j : Nat) + 1 by omega, changed_odd]
        simp only [tick, rule, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft]
        simp
        cases u.testBit (j + 1) <;> cases v.testBit (j + 1) <;> cases v.testBit j <;> rfl
    · rw [changed_odd, changed_odd, show 2 * (j : Int) + 1 - 1 = 2 * (j : Nat) by omega,
        show 2 * (j : Int) + 1 + 1 = 2 * ((j + 1 : Nat) : Int) by omega, changed_even, changed_even]
      simp only [tick, rule, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
      rw [Nat.add_comm 1 j]
      cases u.testBit j <;> cases v.testBit j <;> cases u.testBit (j + 1) <;> rfl

private theorem front_changed {u v m : Nat} (h : u % 2 ^ m = 0 ∧ v % 2 ^ m = 0 ∧
    (u.testBit m || v.testBit m) = true) : FrontAt (changed u v) (2 * m) := by
  obtain ⟨hu, hv, off⟩ := h
  have low : ∀ {w j : Nat}, w % 2 ^ m = 0 → j < m → w.testBit j = false := by
    intro w j hw hj
    have := Nat.testBit_mod_two_pow w m j
    rw [hw] at this
    simpa [hj] using this.symm
  refine ⟨by omega, fun i hi => ?_, fun n => ?_⟩
  · by_cases lt : i < 0
    · exact changed_left _ _ lt
    · by_cases e : i % 2 = 0
      · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = 2 * j := ⟨(i / 2).toNat, by omega⟩
        rw [changed_even, low hu (by omega), cb_even e]
      · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = 2 * j + 1 := ⟨(i / 2).toNat, by omega⟩
        rw [changed_odd, low hv (by omega), cb_odd (by omega)]; rfl
  · rw [changed_even, changed_odd] at n
    revert off n
    cases u.testBit m <;> cases v.testBit m <;> simp

/-- One finite change of the checkerboard is at `2 t + 4` at every `t = 2, 6, 10, …, 42`, so neither
the 2 nor the 4 in the speed gap can be lowered on its own. -/
theorem attained : ∃ x : Int → Bool, FinPert x ∧ FrontAt x 0 ∧ ¬ Lock x 0 ∧
    ∀ j : Nat, j < 11 → FrontAt (evol x (4 * j + 2)) (2 * (4 * j + 2 : Nat) + 4) := by
  have f : FrontAt (changed 0x821f0964a93f1d 0x1bc49156ba8cb) 0 :=
    front_changed (m := 0) (by decide)
  refine ⟨changed 0x821f0964a93f1d 0x1bc49156ba8cb, ⟨0, 112, ?_⟩, f, ?_, fun j hj => ?_⟩
  · intro i hi
    by_cases lt : i < 0
    · exact changed_left _ _ lt
    have high : ∀ {w k : Nat}, w < 2 ^ 56 → 56 ≤ k → w.testBit k = false := fun hw hk =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
    by_cases e : i % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = 2 * j := ⟨(i / 2).toNat, by omega⟩
      rw [changed_even, high (by decide) (by omega), cb_even e]
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = 2 * j + 1 := ⟨(i / 2).toNat, by omega⟩
      rw [changed_odd, high (by decide) (by omega), cb_odd (by omega)]; rfl
  · rw [lock_iff f]; decide +kernel
  · rw [evol_changed (_, _)]
    have key : ∀ j < 11, ∀ s, s = Nat.repeat tick (4 * j + 2) (0x821f0964a93f1d, 0x1bc49156ba8cb) →
        s.1 % 2 ^ (4 * j + 4) = 0 ∧ s.2 % 2 ^ (4 * j + 4) = 0 ∧
          (s.1.testBit (4 * j + 4) || s.2.testBit (4 * j + 4)) = true := by
      intro j hj s e
      subst e
      revert j
      decide +kernel
    have := front_changed (key j hj _ rfl)
    rwa [show (2 * ((4 * j + 2 : Nat) : Int) + 4) = 2 * ((4 * j + 4 : Nat) : Int) by omega]

end Ruliology.CellularAutomata.Rule30CheckerboardFronts
