module

public import Ruliology.CellularAutomata.Rule30SpecialBlock
public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# A block in a Rule 90 world that computes Rule 30

The cells `0, …, m` follow a joint rule `F` of their own colors and the two neighbors of the block (`Rule30SpecialBlock.Block`). Every other cell follows Rule 90, and the first
row has finitely many black cells. Rule 90 alone has an explicit solution. With a few changed cells it can run a computation that never ends: the half line beside the block works as
a tape. This world is not Rule 30, and nothing here decides Problem 1.

* `thirty_inside`: **Rule 30 inside a Rule 90 world.** For one explicit block of six cells (`Thirty`) and the start with the three black cells `-8`, `3` and `5`, the cell `5` shows
  every row of Rule 30 from a single black cell, one after another: for `|p| ≤ k` the color `Rule30Jen.cell k p` at the tick `8 * 2^k - 8 + 3 * (k + p)`.
* `sweeps`: **the general form.** A machine with finitely many control bits that reads a page letter by letter and writes the next page (`Sweeper`) runs in a block with four more
  cells, forever, from a start with finitely many black cells (`first_finite`), if every page is white from its middle on.

`Rule30BlockMachines` applies `sweeps` to every cellular automaton and every Turing machine.

**Method.**
1. What the last cell of the block shows comes back to the block after `2, 4, 8, 16, …` ticks (`Rule30SpecialBlock.east_echo`).
2. The block writes the page `n` at the ticks `2^n, …, 2^(n+1) - 1`, one letter at every third tick (a *place*), and shows white in between. Two places of one page differ by a
   multiple of `3`, and that is never a power of two. So at a place nothing of the same page comes back, and of all older pages only the page directly before does, letter by letter
   in the right order (`page_back`).
3. One black tick of the cell `0` at the beginning comes back from the other side exactly when a page begins (`mark`).
4. The start: show the page mark and the first page by force. The row after that has finitely many black cells, and from then on the block follows its own rule (`begun`, `first`).

**Limits.** The block has a joint rule: its cells see each other. A page has twice as many ticks as the one before, so row `k` appears only after about `2^k` ticks.

**Related work.** Automata whose rule differs from a default rule at finitely many cells: A. Dennunzio, E. Formenti, J. Provillard, *Non-uniform cellular automata: classes, dynamics,
and decidability*, Inform. and Comput. 215 (2012), 32–46 (arXiv:1107.5228).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BlockComputer

open Rule30NinetyWest (echo left_echo outside)
open Rule30SpecialBlock (Block east_echo)
open Rule30PeriodTwoSideways (FinConfig)
open Rule30Jen (cell EventuallyPeriodic)

/-! ### The machine -/

/-- **The machine.** The cells `0, …, m` follow the joint rule `F` of the left neighbor of the block, the colors of the block and its right neighbor. Every other cell follows
Rule 90. The first row is `r`. -/
def evolve (m : Nat) (F : Bool → (Nat → Bool) → Bool → Nat → Bool) (r : Int → Bool) : Nat → Int → Bool
  | 0, p => r p
  | t+1, p => if 0 ≤ p ∧ p ≤ m then F (evolve m F r t (-1)) (fun j => decide (j ≤ m) && evolve m F r t (j:Int)) (evolve m F r t (m+1)) p.toNat
      else xor (evolve m F r t (p-1)) (evolve m F r t (p+1))

/-- it is the machine of `Rule30SpecialBlock` -/
theorem evolve_block (m : Nat) (F : Bool → (Nat → Bool) → Bool → Nat → Bool) (r : Int → Bool) : Block m F (evolve m F r) where
  ninety t p h := by rw [evolve, ite_eq_right (by omega)]
  inside t i h := by rw [evolve, ite_eq_left (by omega)]; rfl

/-- the first row determines the run -/
theorem eq_evolve {m : Nat} {F : Bool → (Nat → Bool) → Bool → Nat → Bool} {x : Nat → Int → Bool} (b : Block m F x) (t : Nat) (p : Int) : x t p = evolve m F (x 0) t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    by_cases h : 0 ≤ p ∧ p ≤ m
    · obtain ⟨i, rfl⟩ : ∃ i : Nat, p = (i:Int) := ⟨p.toNat, by omega⟩
      rw [b.inside t i (by omega), (evolve_block m F (x 0)).inside t i (by omega), ih, ih]; congr 1; funext j; rw [ih]
    · rw [b.ninety t p (by omega), (evolve_block m F (x 0)).ninety t p (by omega), ih, ih]

/-! ### What comes back from a page -/

theorem echo_white {f : Nat → Bool} {k t : Nat} (h : ∀ j, 1 ≤ j → j ≤ k → f (t+1-2^j) = false) : echo f k t = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [echo, ih (fun j a b => h j a (by omega)), h (k+1) (by omega) (Nat.le_refl _)]; rfl

theorem pow_le {a b : Nat} (h : a ≤ b) : 2^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h

theorem pow_succ' (a : Nat) : 2^(a+1) = 2*2^a := by rw [Nat.pow_succ]; omega

theorem sub_eq {a b c : Nat} (h : a = c + b) : a - b = c := by omega

theorem three (a : Nat) : 2^a % 3 ≠ 0 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ']; omega

/-- **The page mark.** One black tick at the beginning comes back exactly at the powers of two. -/
theorem mark {f : Nat → Bool} (h : ∀ s, f s = decide (s = 0)) {n t : Nat} (hn : 1 ≤ n) (lo : 2^n ≤ t+1) : echo f n t = decide (t+1 = 2^n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have e := pow_succ' k
  have p := Nat.two_pow_pos k
  rw [echo, echo_white (fun j _ hj => by
    rw [h]; have := pow_le hj; exact decide_eq_false (by omega)), h, Bool.false_xor]
  exact decide_eq_decide.2 (by omega)

/-- **The page comes back.** A tape is written only at every third tick of a page, and the page `n+1` is white from its middle on. Then at every third tick of the page
`n+2` the echo of the tape is the page `n+1`, and nothing else. -/
theorem page_back {c : Nat → Bool} {n r : Nat} (zero : c 0 = false)
    (off : ∀ a u, u < 2^a → 2^a + u < 2^(n+2) + r → u % 3 ≠ 0 → c (2^a + u) = false)
    (white : ∀ u, 2^n ≤ u → u < 2^(n+1) → c (2^(n+1) + u) = false) (hr : r < 2^(n+2)) (h3 : r % 3 = 0) :
    echo c (n+2) (2^(n+2) + r - 1) = (decide (r < 2^(n+1)) && c (2^(n+1) + r)) := by
  have e1 := pow_succ' n
  have e2 : 2^(n+2) = 2*2^(n+1) := pow_succ' (n+1)
  have p := Nat.two_pow_pos n
  have t : 2^(n+2) + r - 1 + 1 = 2^(n+2) + r := by omega
  -- the page before last, and the older ones
  have old : c r = false := by
    rcases Nat.eq_zero_or_pos r with z | z
    · rw [z]; exact zero
    · obtain ⟨lo, up⟩ := (Nat.log2_eq_iff (n := r) (by omega)).1 rfl
      have := three r.log2
      have s := pow_succ' r.log2
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le lo
      rw [hu]; exact off r.log2 u (by omega) (by omega) (by omega)
  have near : echo c n (2^(n+2) + r - 1) = false := echo_white fun j _ hj => by
    have q := pow_le hj
    have := three j
    have pj := Nat.two_pow_pos j
    rw [t]
    by_cases b : 2^j ≤ r
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le b
      rw [sub_eq (show 2^(n+2) + r = 2^(n+2) + u + 2^j by omega)]
      exact off (n+2) u (by omega) (by omega) (by omega)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2^j ≤ 2^(n+1) + r by omega)
      rw [sub_eq (show 2^(n+2) + r = 2^(n+1) + d + 2^j by omega)]
      exact white d (by omega) (by omega)
  rw [echo, echo, near, t, show 2^(n+2) + r - 2^(n+1+1) = r from Nat.add_sub_cancel_left (2^(n+2)) r, old, Bool.false_xor, Bool.xor_false,
    sub_eq (show 2^(n+2) + r = 2^(n+1) + r + 2^(n+1) by omega)]
  by_cases b : r < 2^(n+1)
  · simp [b]
  · have := three (n+1)
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2^(n+1) ≤ r by omega)
    have w := off (n+2) u (by omega) (by omega) (by omega)
    rw [show 2^(n+1) + r = 2^(n+2) + u by omega, w]; simp

/-! ### Machines that sweep over a tape -/

/-- A machine with `c` control bits that sweeps over the pages of a tape. At the first place of a page it applies `start` to its control bits. At a place with the old letter
`r` it writes the new letter `out g r` and goes on with the control bits `next g r`. -/
structure Sweeper where
  /-- the number of control bits -/
  c : Nat
  /-- what it does with its control bits at the beginning of a page -/
  start : (Nat → Bool) → Nat → Bool
  /-- the next control bits -/
  next : (Nat → Bool) → Bool → Nat → Bool
  /-- the letter it writes -/
  out : (Nat → Bool) → Bool → Bool

/-- the first `c` bits -/
def mask (c : Nat) (g : Nat → Bool) : Nat → Bool := fun j => decide (j < c) && g j

theorem mask_congr {c : Nat} {g h : Nat → Bool} (e : ∀ j, j < c → g j = h j) : mask c g = mask c h := by
  funext j; unfold mask; by_cases hj : j < c
  · rw [e j hj]
  · simp [hj]

theorem mask_mask (c : Nat) (g : Nat → Bool) : mask c (mask c g) = mask c g := by
  funext j; unfold mask; by_cases hj : j < c <;> simp [hj]

theorem mask_at {c j : Nat} {g : Nat → Bool} (h : j < c) : mask c g j = g j := by simp [mask, h]

namespace Sweeper

/-- the control bits before the place `i` of the old page `T`, if the last page was left with the bits `g` -/
def state (A : Sweeper) (g T : Nat → Bool) : Nat → Nat → Bool
  | 0 => A.start (mask A.c g)
  | i+1 => mask A.c (A.next (A.state g T i) (T i))

/-- the new page -/
def page (A : Sweeper) (g T : Nat → Bool) (i : Nat) : Bool := A.out (A.state g T i) (T i)

/-- the number of places of the page `n`, which has the `2^n` ticks `2^n, …, 2^(n+1) - 1` -/
def places (n : Nat) : Nat := (2^n - 1)/3 + 1

/-- the pages and the control bits at their ends; the first page has the number `n` -/
def pages (A : Sweeper) (n : Nat) (T : Nat → Bool) : Nat → (Nat → Bool) × (Nat → Bool)
  | 0 => (T, fun _ => false)
  | k+1 => (A.page (A.pages n T k).2 (A.pages n T k).1, A.state (A.pages n T k).2 (A.pages n T k).1 (places (n+k+1)))

/-- **The block.** The cell `0` is white. The cells `1, …, c` show the control bits. The cell `c+1` is black at the places, the cell `c+2` one tick later, and the cell `c+3`
is the tape. The left neighbor `l` is the page mark, and the right neighbor `r` is the old letter. -/
def rule (A : Sweeper) (l : Bool) (s : Nat → Bool) (r : Bool) (i : Nat) : Bool :=
  if i = 0 then false
  else if i ≤ A.c then
    (if l || !(s (A.c+1) || s (A.c+2)) then A.next (if l then A.start (mask A.c fun j => s (j+1)) else mask A.c fun j => s (j+1)) r (i-1) else s i)
  else if i = A.c+1 then l || !(s (A.c+1) || s (A.c+2))
  else if i = A.c+2 then !l && s (A.c+1)
  else (l || !(s (A.c+1) || s (A.c+2))) && A.out (if l then A.start (mask A.c fun j => s (j+1)) else mask A.c fun j => s (j+1)) r

end Sweeper

/-- White half lines beside the block `0, …, m`, one black tick of the cell `0` at the beginning, and the rule of the block from the tick `B` on. -/
structure Setting (A : Sweeper) (B : Nat) (y : Nat → Int → Bool) : Prop where
  ninety : ∀ t p, p < 0 ∨ ((A.c+3 : Nat):Int) < p → y (t+1) p = xor (y t (p-1)) (y t (p+1))
  white : ∀ p, p < 0 ∨ ((A.c+3 : Nat):Int) < p → y 0 p = false
  pulse : ∀ t, y t 0 = decide (t = 0)
  free : ∀ t, B ≤ t → ∀ i, i ≤ A.c+3 → y (t+1) (i:Int) = A.rule (y t (-1)) (fun j => decide (j ≤ A.c+3) && y t (j:Int)) (y t ((A.c+3 : Nat)+1)) i

/-- The cells `1, …, c+2` at the tick `u` of a page, while the block reads the old page `T`. -/
structure Bits (A : Sweeper) (g T : Nat → Bool) (u : Nat) (r : Int → Bool) : Prop where
  control : ∀ j : Nat, j < A.c → r ((j+1 : Nat):Int) = A.state g T (u/3+1) j
  place : r ((A.c+1 : Nat):Int) = decide (u % 3 = 0)
  after : r ((A.c+2 : Nat):Int) = decide (u % 3 = 1)

/-- What the block shows at the tick `u` of a page: its bits, and the new page on the tape. -/
structure Shows (A : Sweeper) (g T : Nat → Bool) (u : Nat) (r : Int → Bool) : Prop extends Bits A g T u r where
  tape : r ((A.c+3 : Nat):Int) = (decide (u % 3 = 0) && A.page g T (u/3))

variable {A : Sweeper} {B : Nat} {y : Nat → Int → Bool}

theorem Setting.left (h : Setting A B y) {n t : Nat} (hn : 1 ≤ n) (lo : 2^n ≤ t+1) (up : t+1 < 2^(n+1)) : y t (-1) = decide (t+1 = 2^n) := by
  rw [left_echo (x := y) (M := 0) (fun t p q => h.ninety t p (Or.inl q)) (fun p q => h.white p (Or.inl (by omega))) lo (by omega)]
  exact mark h.pulse hn lo

theorem Setting.right (h : Setting A B y) {n t : Nat} (lo : 2^n ≤ t+1) (up : t+1 < 2^(n+1)) :
    y t ((A.c+3 : Nat)+1) = echo (fun s => y s ((A.c+3 : Nat):Int)) n t :=
  east_echo (x := y) (m := A.c+3) (M := 0) (fun t p q => h.ninety t p (Or.inr q)) (fun p q => h.white p (Or.inr (by omega))) lo (by omega)

/-- **One tick.** The old page `T` is on the tape and white from its middle on, and nothing was written beside the places. Then the block makes the next tick of the new page. -/
theorem turn (h : Setting A B y) {n u : Nat} {g T : Nat → Bool} (zero : y 0 ((A.c+3 : Nat):Int) = false)
    (off : ∀ a v, v < 2^a → 2^a + v < 2^(n+2) + u → v % 3 ≠ 0 → y (2^a + v) ((A.c+3 : Nat):Int) = false)
    (old : ∀ v, v < 2^(n+1) → v % 3 = 0 → y (2^(n+1) + v) ((A.c+3 : Nat):Int) = T (v/3)) (half : ∀ i, 2^n ≤ 3*i → T i = false)
    (hu : u < 2^(n+2)) (hB : B + 1 ≤ 2^(n+2) + u)
    (before : if u = 0 then ∀ j, j < A.c → y (2^(n+2) - 1) ((j+1 : Nat):Int) = g j else Bits A g T (u-1) (y (2^(n+2) + u - 1))) :
    Shows A g T u (y (2^(n+2) + u)) := by
  have p := Nat.two_pow_pos n
  have e1 := pow_succ' n
  have e2 : 2^(n+2) = 2*2^(n+1) := pow_succ' (n+1)
  have e3 := pow_succ' (n+2)
  have l : y (2^(n+2) + u - 1) (-1) = decide (u = 0) := by
    rw [h.left (n := n+2) (by omega) (by omega) (by omega)]; exact decide_eq_decide.2 (by omega)
  have r : u % 3 = 0 → y (2^(n+2) + u - 1) ((A.c+3 : Nat)+1) = T (u/3) := fun h3 => by
    rw [h.right (n := n+2) (by omega) (by omega), page_back zero off (fun v a b => by
      by_cases v3 : v % 3 = 0
      · rw [old v b v3]; exact half _ (by omega)
      · exact off (n+1) v b (by omega) v3) hu h3]
    by_cases b : u < 2^(n+1)
    · rw [old u b h3]; simp [b]
    · rw [half (u/3) (by omega)]; simp [b]
  have step : ∀ i, i ≤ A.c+3 → y (2^(n+2) + u) (i:Int) = A.rule (decide (u = 0)) (fun j => decide (j ≤ A.c+3) && y (2^(n+2) + u - 1) (j:Int))
      (y (2^(n+2) + u - 1) ((A.c+3 : Nat)+1)) i := fun i hi => by
    have := h.free (2^(n+2) + u - 1) (by omega) i hi
    rwa [l, show 2^(n+2) + u - 1 + 1 = 2^(n+2) + u by omega] at this
  rcases Nat.eq_zero_or_pos u with z | z
  · -- the first place of the page
    subst z
    rw [ite_eq_left rfl] at before
    have q : (mask A.c fun j => decide (j+1 ≤ A.c+3) && y (2^(n+2) + 0 - 1) ((j+1 : Nat):Int)) = mask A.c g := mask_congr fun j hj => by
      rw [show 2^(n+2) + 0 - 1 = 2^(n+2) - 1 by omega, before j hj]; simp; omega
    have r0 := r rfl
    refine ⟨⟨fun j hj => ?_, ?_, ?_⟩, ?_⟩
    · rw [step (j+1) (by omega), Sweeper.rule, ite_eq_right (by omega), ite_eq_left (by omega), r0]
      simp only [decide_true, Bool.true_or, ite_true, q, Nat.add_sub_cancel]
      show _ = mask A.c _ j
      rw [mask_at hj]; rfl
    · rw [step (A.c+1) (by omega), Sweeper.rule, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; simp
    · rw [step (A.c+2) (by omega), Sweeper.rule, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; simp
    · rw [step (A.c+3) (by omega), Sweeper.rule, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), r0]
      simp only [decide_true, Bool.true_or, ite_true, q, Bool.true_and]; rfl
  · rw [ite_eq_right (by omega)] at before
    have no : decide (u = 0) = false := decide_eq_false (by omega)
    have s1 : (decide (A.c+1 ≤ A.c+3) && y (2^(n+2) + u - 1) ((A.c+1 : Nat):Int)) = decide ((u-1) % 3 = 0) := by
      rw [before.place]; simp
    have s2 : (decide (A.c+2 ≤ A.c+3) && y (2^(n+2) + u - 1) ((A.c+2 : Nat):Int)) = decide ((u-1) % 3 = 1) := by
      rw [before.after]; simp
    have pl : (decide (u = 0) || !(decide ((u-1) % 3 = 0) || decide ((u-1) % 3 = 1))) = decide (u % 3 = 0) := by
      rw [no, Bool.false_or, ← Bool.decide_or, ← decide_not]; exact decide_eq_decide.2 (by omega)
    have q : (mask A.c fun j => decide (j+1 ≤ A.c+3) && y (2^(n+2) + u - 1) ((j+1 : Nat):Int)) = A.state g T ((u-1)/3+1) :=
      (mask_congr fun j hj => by rw [before.control j hj, decide_eq_true (show j+1 ≤ A.c+3 by omega), Bool.true_and]; rfl).trans (mask_mask _ _)
    refine ⟨⟨fun j hj => ?_, ?_, ?_⟩, ?_⟩
    · rw [step (j+1) (by omega), Sweeper.rule, ite_eq_right (by omega), ite_eq_left (by omega), s1, s2, pl, q, no]
      by_cases h3 : u % 3 = 0
      · rw [r h3, show (u-1)/3+1 = u/3 by omega]
        simp only [h3, decide_true, ite_true, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
        show _ = mask A.c _ j
        rw [mask_at hj]
      · simp only [h3, decide_false, Bool.false_eq_true, ite_false]
        rw [before.control j hj, show (u-1)/3 = u/3 by omega]; simp; omega
    · rw [step (A.c+1) (by omega), Sweeper.rule, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, s1, s2, pl]
    · rw [step (A.c+2) (by omega), Sweeper.rule, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, s1, no]
      simp; omega
    · rw [step (A.c+3) (by omega), Sweeper.rule, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), s1, s2, pl, q, no]
      by_cases h3 : u % 3 = 0
      · rw [r h3, show (u-1)/3+1 = u/3 by omega]; simp [h3, Sweeper.page]
      · simp [h3]

/-- **All pages.** The first page has the number `d+1`, the pages before it are white, and the control bits are white at its end. Every page is white from its middle on.
Then the block makes every later page by sweeping over the page before. -/
theorem book (h : Setting A B y) {d : Nat} {T : Nat → Bool} (hB : B + 1 ≤ 2^(d+2)) (zero : y 0 ((A.c+3 : Nat):Int) = false)
    (early : ∀ a v, v < 2^a → a ≤ d → y (2^a + v) ((A.c+3 : Nat):Int) = false)
    (first : ∀ v, v < 2^(d+1) → y (2^(d+1) + v) ((A.c+3 : Nat):Int) = (decide (v % 3 = 0) && T (v/3)))
    (bits : ∀ j : Nat, j < A.c → y (2^(d+2) - 1) ((j+1 : Nat):Int) = false)
    (half : ∀ k i, 2^(d+k) ≤ 3*i → (A.pages (d+1) T k).1 i = false) (k : Nat) :
    (∀ v, v < 2^(d+k+1) → y (2^(d+k+1) + v) ((A.c+3 : Nat):Int) = (decide (v % 3 = 0) && (A.pages (d+1) T k).1 (v/3))) ∧
    ∀ u, u < 2^(d+k+2) → Shows A (A.pages (d+1) T k).2 (A.pages (d+1) T k).1 u (y (2^(d+k+2) + u)) := by
  -- one more page
  have more : ∀ k, (∀ a v, v < 2^a → a ≤ d+k+1 → v % 3 ≠ 0 → y (2^a + v) ((A.c+3 : Nat):Int) = false) →
      (∀ v, v < 2^(d+k+1) → y (2^(d+k+1) + v) ((A.c+3 : Nat):Int) = (decide (v % 3 = 0) && (A.pages (d+1) T k).1 (v/3))) →
      (∀ j : Nat, j < A.c → y (2^(d+k+2) - 1) ((j+1 : Nat):Int) = (A.pages (d+1) T k).2 j) →
      ∀ u, u < 2^(d+k+2) → Shows A (A.pages (d+1) T k).2 (A.pages (d+1) T k).1 u (y (2^(d+k+2) + u)) := by
    intro k off tape last u
    induction u using Nat.strongRecOn with
    | _ u ih =>
      intro hu
      have grow : 2^(d+2) ≤ 2^(d+k+2) := pow_le (by omega)
      refine turn h zero (fun a v va lt v3 => ?_) (fun v hv v3 => by rw [tape v hv]; simp [v3]) (fun i hi => half k i hi) hu (by omega) ?_
      · rcases Nat.lt_trichotomy a (d+k+2) with c | c | c
        · exact off a v va (by omega) v3
        · subst c
          have := (ih v (by omega) va).tape
          rw [this]; simp [v3]
        · have q := pow_le (show d+k+3 ≤ a from c)
          have e : 2^(d+k+3) = 2*2^(d+k+2) := pow_succ' (d+k+2)
          omega
      · by_cases z : u = 0
        · rw [ite_eq_left z]; exact last
        · rw [ite_eq_right z]
          have := (ih (u-1) (by omega) (by omega)).toBits
          rwa [show 2^(d+k+2) + (u-1) = 2^(d+k+2) + u - 1 by omega] at this
  have all : ∀ k, (∀ a v, v < 2^a → a ≤ d+k+1 → v % 3 ≠ 0 → y (2^a + v) ((A.c+3 : Nat):Int) = false) ∧
      (∀ v, v < 2^(d+k+1) → y (2^(d+k+1) + v) ((A.c+3 : Nat):Int) = (decide (v % 3 = 0) && (A.pages (d+1) T k).1 (v/3))) ∧
      (∀ j : Nat, j < A.c → y (2^(d+k+2) - 1) ((j+1 : Nat):Int) = (A.pages (d+1) T k).2 j) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun a v va ha v3 => ?_, first, bits⟩
      rcases Nat.lt_or_ge d a with c | c
      · obtain rfl : a = d+1 := by omega
        rw [first v va]; simp [v3]
      · exact early a v va c
    | succ k ih =>
      obtain ⟨off, tape, last⟩ := ih
      have s := more k off tape last
      have tape' : ∀ v, v < 2^(d+(k+1)+1) → y (2^(d+(k+1)+1) + v) ((A.c+3 : Nat):Int) = (decide (v % 3 = 0) && (A.pages (d+1) T (k+1)).1 (v/3)) :=
        fun v hv => (s v hv).tape
      refine ⟨fun a v va ha v3 => ?_, tape', fun j hj => ?_⟩
      · rcases Nat.lt_or_ge (d+k+1) a with c | c
        · obtain rfl : a = d+(k+1)+1 := by omega
          rw [tape' v va]; simp [v3]
        · exact off a v va c v3
      · have p := Nat.two_pow_pos (d+k+2)
        have e : 2^(d+(k+1)+2) = 2*2^(d+k+2) := pow_succ' (d+k+2)
        have := (s (2^(d+k+2) - 1) (by omega)).control j hj
        rw [show 2^(d+(k+1)+2) - 1 = 2^(d+k+2) + (2^(d+k+2) - 1) by omega, this]
        show _ = A.state _ _ (Sweeper.places (d+1+k+1)) j
        rw [Sweeper.places, show d+1+k+1 = d+k+2 by omega]
  obtain ⟨off, tape, last⟩ := all k
  exact ⟨tape, more k off tape last⟩

/-! ### A forced beginning -/

/-- White half lines beside a block that shows the colors `w` up to the tick `H` and follows its rule `F` from then on. -/
def begun (m : Nat) (F : Bool → (Nat → Bool) → Bool → Nat → Bool) (w : Nat → Nat → Bool) (H : Nat) : Nat → Int → Bool
  | 0, p => if 0 ≤ p ∧ p ≤ m then w 0 p.toNat else false
  | t+1, p => if 0 ≤ p ∧ p ≤ m then
      (if t < H then w (t+1) p.toNat else F (begun m F w H t (-1)) (fun j => decide (j ≤ m) && begun m F w H t (j:Int)) (begun m F w H t (m+1)) p.toNat)
      else xor (begun m F w H t (p-1)) (begun m F w H t (p+1))

section
variable {m : Nat} {F : Bool → (Nat → Bool) → Bool → Nat → Bool} {w : Nat → Nat → Bool} {H : Nat}

theorem begun_early {t i : Nat} (ht : t ≤ H) (hi : i ≤ m) : begun m F w H t (i:Int) = w t i := by
  cases t with
  | zero => rw [begun, ite_eq_left (by omega)]; rfl
  | succ t => rw [begun, ite_eq_left (by omega), ite_eq_left (by omega)]; rfl

theorem begun_free {t i : Nat} (ht : H ≤ t) (hi : i ≤ m) : begun m F w H (t+1) (i:Int) =
    F (begun m F w H t (-1)) (fun j => decide (j ≤ m) && begun m F w H t (j:Int)) (begun m F w H t (m+1)) i := by
  rw [begun, ite_eq_left (by omega), ite_eq_right (by omega)]; rfl

theorem begun_out {t : Nat} {p : Int} (h : p < 0 ∨ (m:Int) < p) : begun m F w H (t+1) p = xor (begun m F w H t (p-1)) (begun m F w H t (p+1)) := by
  rw [begun, ite_eq_right (by omega)]

theorem begun_white {p : Int} (h : p < 0 ∨ (m:Int) < p) : begun m F w H 0 p = false := by rw [begun, ite_eq_right (by omega)]

theorem begun_block : Block m F fun t => begun m F w H (t+H) where
  ninety t p h := by show begun m F w H (t+1+H) p = _; rw [show t+1+H = t+H+1 by omega]; exact begun_out h
  inside t i h := by show begun m F w H (t+1+H) (i:Int) = _; rw [show t+1+H = t+H+1 by omega]; exact begun_free (by omega) h

/-- after `t` ticks everything more than `t` cells away from the block is white -/
theorem begun_far {t : Nat} {p : Int} (h : p < -(t:Int) ∨ (m:Int) + t < p) : begun m F w H t p = false := by
  induction t generalizing p with
  | zero => exact begun_white (by omega)
  | succ t ih => rw [begun_out (by omega), ih (by omega), ih (by omega)]; rfl

theorem begun_finite : FinConfig (begun m F w H (0+H)) := ⟨m + H, fun p h => begun_far (by omega)⟩

end

/-- a black tick of the cell `0` at the beginning, then the first page on the tape -/
def opening (c d : Nat) (T : Nat → Bool) (t i : Nat) : Bool :=
  if i = 0 then decide (t = 0) else if i = c+3 then decide (2^(d+1) ≤ t) && (decide ((t - 2^(d+1)) % 3 = 0) && T ((t - 2^(d+1))/3)) else false

/-- The start of a sweeping machine with the first page `T`, which has the number `d+1`: the row after `2^(d+2) - 1` forced ticks. -/
def Sweeper.first (A : Sweeper) (d : Nat) (T : Nat → Bool) : Int → Bool :=
  begun (A.c+3) A.rule (opening A.c d T) (2^(d+2) - 1) (0 + (2^(d+2) - 1))

theorem first_finite (A : Sweeper) (d : Nat) (T : Nat → Bool) : FinConfig (A.first d T) := begun_finite

/-- **A block that sweeps.** From the start `A.first d T`, which has finitely many black cells, the block writes all later pages of the sweeping machine `A`: the page `k+1`
begins at the tick `2^(d+k+2) - 2^(d+2) + 1`. Every page has to be white from its middle on. -/
theorem sweeps (A : Sweeper) (d : Nat) (T : Nat → Bool) (half : ∀ k i, 2^(d+k) ≤ 3*i → (A.pages (d+1) T k).1 i = false) {k u t : Nat} (hu : u < 2^(d+k+2))
    (ht : t + 2^(d+2) = 2^(d+k+2) + u + 1) : Shows A (A.pages (d+1) T k).2 (A.pages (d+1) T k).1 u (evolve (A.c+3) A.rule (A.first d T) t) := by
  have p := Nat.two_pow_pos (d+1)
  have e : 2^(d+2) = 2*2^(d+1) := pow_succ' (d+1)
  have run : evolve (A.c+3) A.rule (A.first d T) t = begun (A.c+3) A.rule (opening A.c d T) (2^(d+2) - 1) (t + (2^(d+2) - 1)) :=
    funext fun p => (eq_evolve (begun_block (F := A.rule)) t p).symm
  rw [run]
  have setting : Setting A (2^(d+2) - 1) (begun (A.c+3) A.rule (opening A.c d T) (2^(d+2) - 1)) := by
    refine ⟨fun t p h => begun_out h, fun p h => begun_white h, fun t => ?_, fun t h i hi => begun_free h hi⟩
    rcases Nat.lt_or_ge (2^(d+2) - 1) t with c | c
    · obtain ⟨t, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
      have := begun_free (m := A.c+3) (F := A.rule) (w := opening A.c d T) (H := 2^(d+2) - 1) (t := t) (i := 0) (by omega) (by omega)
      rw [show (0:Int) = ((0:Nat):Int) from rfl, this]; simp [Sweeper.rule]
    · have := begun_early (m := A.c+3) (F := A.rule) (w := opening A.c d T) c (i := 0) (by omega)
      rw [show (0:Int) = ((0:Nat):Int) from rfl, this]; simp [opening]
  have early : ∀ t, t ≤ 2^(d+2) - 1 → begun (A.c+3) A.rule (opening A.c d T) (2^(d+2) - 1) t ((A.c+3 : Nat):Int) =
      (decide (2^(d+1) ≤ t) && (decide ((t - 2^(d+1)) % 3 = 0) && T ((t - 2^(d+1))/3))) := fun t ht => by
    rw [begun_early ht (Nat.le_refl _), opening, ite_eq_right (by omega), ite_eq_left rfl]
  have := (book setting (d := d) (T := T) (by omega) (by rw [early 0 (by omega), decide_eq_false (by omega), Bool.false_and]) (fun a v va ha => by
      have q := pow_le (show a+1 ≤ d+1 by omega)
      have := pow_succ' a
      rw [early _ (by omega), decide_eq_false (by omega), Bool.false_and])
    (fun v hv => by rw [early _ (by omega), decide_eq_true (by omega), Nat.add_sub_cancel_left, Bool.true_and])
    (fun j hj => by rw [begun_early (Nat.le_refl _) (by omega), opening, ite_eq_right (by omega), ite_eq_right (by omega)]) half k).2 u hu
  rwa [show 2^(d+k+2) + u = t + (2^(d+2) - 1) by omega] at this

/-! ### Rule 30 in a block of six cells -/

/-- **Six cells that compute Rule 30.** The cell `0` is white. The cells `1` and `2` show the last two letters, the cells `3` and `4` count to three, and the cell `5` is the
tape. `l` is the left neighbor of the block and `r` its right neighbor. -/
def Thirty (l : Bool) (s : Nat → Bool) (r : Bool) : Nat → Bool
  | 0 => false
  | 1 => if l || !(s 3 || s 4) then r else s 1
  | 2 => if l || !(s 3 || s 4) then !l && s 1 else s 2
  | 3 => l || !(s 3 || s 4)
  | 4 => !l && s 3
  | _ => (l || !(s 3 || s 4)) && xor (!l && s 2) ((!l && s 1) || r)

/-- the same block as a sweeping machine with two control bits -/
def thirty : Sweeper where
  c := 2
  start _ _ := false
  next g r j := if j = 0 then r else g 0
  out g r := xor (g 1) (g 0 || r)

theorem thirty_rule (l : Bool) (s : Nat → Bool) (r : Bool) {i : Nat} (hi : i ≤ 5) : thirty.rule l s r i = Thirty l s r i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> cases l <;> cases h3 : s 3 <;> cases h4 : s 4 <;>
    simp [Sweeper.rule, thirty, Thirty, mask, h3, h4]

theorem thirty_state (g T : Nat → Bool) (i : Nat) :
    thirty.state g T i 0 = (decide (1 ≤ i) && T (i-1)) ∧ thirty.state g T i 1 = (decide (2 ≤ i) && T (i-2)) := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    refine ⟨by simp [Sweeper.state, mask, thirty], ?_⟩
    have : thirty.state g T (i+1) 1 = thirty.state g T i 0 := by simp [Sweeper.state, mask, thirty]
    rw [this, ih.1, show i+1-2 = i-1 by omega, decide_eq_decide.2 (show 1 ≤ i ↔ 2 ≤ i+1 by omega)]

theorem thirty_white_page (i : Nat) : thirty.page (fun _ => false) (fun _ => false) i = false := by
  have h := thirty_state (fun _ => false) (fun _ => false) i
  show xor (thirty.state _ _ i 1) (thirty.state _ _ i 0 || false) = false
  rw [h.1, h.2]; simp

/-- right of the light cone everything is white -/
theorem cell_far {k : Nat} {p : Int} (h : (k:Int) < p) : cell k p = false := by
  induction k generalizing p with
  | zero => exact decide_eq_false (by omega)
  | succ k ih => show Rule30Jen.rule _ _ _ = _; rw [ih (by omega), ih (by omega), ih (by omega)]; rfl

/-- **The pages are the rows of Rule 30,** each one shifted by one more place. -/
theorem thirty_pages (n k i : Nat) : (thirty.pages n (fun i => decide (i = 0)) k).1 i = cell k ((i:Int) - k) := by
  induction k generalizing i with
  | zero => exact decide_eq_decide.2 (by omega)
  | succ k ih =>
    have h := thirty_state (thirty.pages n (fun i => decide (i = 0)) k).2 (thirty.pages n (fun i => decide (i = 0)) k).1 i
    show xor (thirty.state _ _ i 1) (thirty.state _ _ i 0 || _) = Rule30Jen.rule (cell k _) (cell k _) (cell k _)
    have a : (decide (1 ≤ i) && cell k (((i-1 : Nat):Int) - k)) = cell k ((i:Int) - (k+1 : Nat)) := by
      by_cases c : 1 ≤ i
      · rw [decide_eq_true c, Bool.true_and]; congr 1; omega
      · rw [decide_eq_false c, Bool.false_and, Rule30Jen.cell_eq_false_of_lt _ _ (by omega)]
    have b : (decide (2 ≤ i) && cell k (((i-2 : Nat):Int) - k)) = cell k ((i:Int) - (k+1 : Nat) - 1) := by
      by_cases c : 2 ≤ i
      · rw [decide_eq_true c, Bool.true_and]; congr 1; omega
      · rw [decide_eq_false c, Bool.false_and, Rule30Jen.cell_eq_false_of_lt _ _ (by omega)]
    rw [h.1, h.2, ih, ih, ih, a, b, show (i:Int) - (k+1 : Nat) + 1 = (i:Int) - k by omega]; rfl

theorem room (k : Nat) : 3*k < 2*2^k := by
  induction k with
  | zero => decide
  | succ k ih => have := @Nat.lt_two_pow_self k; have := pow_succ' k; omega

/-- The three black cells of the start, eight ticks after the black tick of the cell `0`. -/
def three_cells (t i : Nat) : Bool := if i = 0 then decide (t = 0) else decide (t = 8 ∧ (i = 3 ∨ i = 5))

/-- the left half line after a black tick of the cell `0` -/
def triangle : Nat → Nat → Bool
  | 0, _ => false
  | t+1, 0 => xor (decide (t = 0)) (triangle t 1)
  | t+1, i+1 => xor (triangle t i) (triangle t (i+2))

/-- **The start:** three black cells. -/
def threeCells (p : Int) : Bool := decide (p = -8 ∨ p = 3 ∨ p = 5)

theorem first_row (p : Int) : begun 5 Thirty three_cells 8 8 p = threeCells p := by
  unfold threeCells
  have left : ∀ t, t ≤ 8 → ∀ i : Nat, begun 5 Thirty three_cells 8 t (-((i+1 : Nat):Int)) = triangle t i := by
    intro t ht
    induction t with
    | zero => exact fun i => begun_white (by omega)
    | succ t ih =>
      intro i
      rw [begun_out (by omega)]
      cases i with
      | zero =>
        have := begun_early (m := 5) (F := Thirty) (w := three_cells) (H := 8) (t := t) (i := 0) (by omega) (by omega)
        rw [show -((0+1 : Nat):Int) + 1 = ((0:Nat):Int) by omega, this, show -((0+1 : Nat):Int) - 1 = -((1+1 : Nat):Int) by omega, ih (by omega), Bool.xor_comm]; rfl
      | succ i =>
        rw [show -((i+1+1 : Nat):Int) + 1 = -((i+1 : Nat):Int) by omega, show -((i+1+1 : Nat):Int) - 1 = -((i+2+1 : Nat):Int) by omega, ih (by omega), ih (by omega), Bool.xor_comm]; rfl
  have right : ∀ t, t ≤ 8 → ∀ p : Int, 5 < p → begun 5 Thirty three_cells 8 t p = false := by
    intro t ht
    induction t with
    | zero => exact fun p h => begun_white (by omega)
    | succ t ih =>
      intro p h
      rw [begun_out (by omega), ih (by omega) (p+1) (by omega), Bool.xor_false]
      by_cases c : p = 6
      · have := begun_early (m := 5) (F := Thirty) (w := three_cells) (H := 8) (t := t) (i := 5) (by omega) (by omega)
        rw [c, show (6:Int) - 1 = ((5:Nat):Int) by omega, this]; simp [three_cells]; omega
      · exact ih (by omega) _ (by omega)
  rcases Int.lt_or_le p 0 with c | c
  · rcases Int.lt_or_le p (-8) with e | e
    · rw [begun_far (by omega), decide_eq_false (by omega)]
    · obtain ⟨i, hi, rfl⟩ : ∃ i : Nat, i < 8 ∧ p = -((i+1 : Nat):Int) := ⟨(-p-1).toNat, by omega, by omega⟩
      rw [left 8 (by omega), (by decide : ∀ i, i < 8 → triangle 8 i = decide (i = 7)) i hi]
      exact decide_eq_decide.2 (by omega)
  · rcases Int.lt_or_le 5 p with e | e
    · rw [right 8 (by omega) p e, decide_eq_false (by omega)]
    · obtain ⟨i, hi, rfl⟩ : ∃ i : Nat, i ≤ 5 ∧ p = (i:Int) := ⟨p.toNat, by omega, by omega⟩
      rw [begun_early (Nat.le_refl _) hi, (by decide : ∀ i, i ≤ 5 → three_cells 8 i = decide (i = 3 ∨ i = 5)) i hi]
      exact decide_eq_decide.2 (by omega)

/-- **Rule 30 inside a Rule 90 world.** Six cells follow the joint rule `Thirty`, and every other cell follows Rule 90. The first row has only three black cells, `-8`, `3` and
`5`. Then the cell `5` shows every row of Rule 30 from a single black cell, one after another: row `k` at every third tick from the tick `8 * 2^k - 8` on. The center color of the
step `k` is the color at the tick `8 * 2^k - 8 + 3 * k`. -/
theorem thirty_inside (k : Nat) (p : Int) (hp : p.natAbs ≤ k) : evolve 5 Thirty threeCells (8 * 2^k - 8 + 3 * (k + p).toNat) 5 = cell k p := by
  have run : ∀ t, evolve 5 Thirty threeCells t 5 = begun 5 Thirty three_cells 8 (t+8) 5 := fun t => by
    rw [eq_evolve (begun_block (F := Thirty)) t 5]; congr 1; funext p; exact (first_row p).symm
  rw [run]
  have setting : Setting thirty 8 (begun 5 Thirty three_cells 8) := by
    refine ⟨fun t p h => begun_out h, fun p h => begun_white h, fun t => ?_, fun t h i hi => by rw [thirty_rule _ _ _ hi]; exact begun_free h hi⟩
    rcases Nat.lt_or_ge 8 t with c | c
    · obtain ⟨t, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
      have := begun_free (m := 5) (F := Thirty) (w := three_cells) (H := 8) (t := t) (i := 0) (by omega) (by omega)
      rw [show (0:Int) = ((0:Nat):Int) from rfl, this]; simp [Thirty]
    · have := begun_early (m := 5) (F := Thirty) (w := three_cells) c (i := 0) (by omega)
      rw [show (0:Int) = ((0:Nat):Int) from rfl, this]; simp [three_cells]
  have early : ∀ t, t < 8 → begun 5 Thirty three_cells 8 t ((5:Nat):Int) = false := fun t ht => by
    rw [begun_early (by omega) (Nat.le_refl _)]; simp [three_cells]; omega
  -- the first page, which the block writes by itself after its first place
  have page : ∀ u, u < 8 → Bits thirty (fun _ => false) (fun _ => false) u (begun 5 Thirty three_cells 8 (8+u)) ∧
      begun 5 Thirty three_cells 8 (8+u) ((5:Nat):Int) = decide (u = 0) := by
    intro u
    induction u using Nat.strongRecOn with
    | _ u ih =>
      intro hu
      by_cases z : u = 0
      · subst z
        have e : ∀ i : Nat, i ≤ 5 → begun 5 Thirty three_cells 8 (8+0) (i:Int) = three_cells 8 i := fun i hi => begun_early (Nat.le_refl _) hi
        refine ⟨⟨fun j hj => ?_, e 3 (by omega), e 4 (by omega)⟩, e 5 (by omega)⟩
        have hj : j < 2 := hj
        have := thirty_state (fun _ => false) (fun _ => false) 1
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · rw [this.1]; exact e 1 (by omega)
        · rw [this.2]; exact e 2 (by omega)
      · have s := turn (n := 1) (u := u) (g := fun _ => false) (T := fun _ => false) setting (early 0 (by omega)) (fun a v va lt v3 => by
            rcases Nat.lt_trichotomy a 3 with c | c | c
            · have q := pow_le (show a+1 ≤ 3 by omega)
              have := pow_succ' a
              exact early _ (by omega)
            · subst c
              have := (ih v (by omega) (by omega)).2
              rw [show 2^3 + v = 8 + v from rfl]; exact this.trans (decide_eq_false (by omega))
            · have q := pow_le (show 4 ≤ a from c)
              omega) (fun v hv _ => early _ (by omega)) (fun _ _ => rfl) (by omega) (by omega) (by
            rw [ite_eq_right z]
            have := (ih (u-1) (by omega) (by omega)).1
            rwa [show 8 + (u-1) = 2^(1+2) + u - 1 by omega] at this)
        refine ⟨s.toBits, s.tape.trans ?_⟩
        rw [thirty_white_page, Bool.and_false, decide_eq_false z]
  have half : ∀ k i, 2^(2+k) ≤ 3*i → (thirty.pages (2+1) (fun i => decide (i = 0)) k).1 i = false := fun k i h => by
    have a := room k
    rw [Nat.pow_add] at h
    rw [thirty_pages, cell_far (by omega)]
  have all := (book setting (d := 2) (T := fun i => decide (i = 0)) (by omega) (early 0 (by omega)) (fun a v va ha => by
      have q := pow_le (show a+1 ≤ 3 by omega)
      have := pow_succ' a
      exact early _ (by omega)) (fun v hv => by
      have := (page v (by omega)).2
      rw [show 2^(2+1) + v = 8 + v from rfl]
      refine this.trans ?_
      rw [← Bool.decide_and]; exact decide_eq_decide.2 (by omega)) (fun j hj => by
      have := (page 7 (by omega)).1.control j hj
      have st := thirty_state (fun _ => false) (fun _ => false) (7/3+1)
      have hj : j < 2 := hj
      refine this.trans ?_
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [st.1, Bool.and_false]
      · rw [st.2, Bool.and_false]) half k).1 (3 * (k + p).toNat) (by
      have a := room k
      have : 2^(2+k+1) = 8 * 2^k := by rw [show 2+k+1 = 3+k by omega, Nat.pow_add]
      omega)
  have pos := Nat.two_pow_pos k
  show begun 5 Thirty three_cells 8 (8 * 2^k - 8 + 3 * (k + p).toNat + 8) ((5:Nat):Int) = _
  rw [show 8 * 2^k - 8 + 3 * (k + p).toNat + 8 = 2^(2+k+1) + 3 * (k + p).toNat by
    rw [show 2+k+1 = 3+k by omega, Nat.pow_add]; omega]
  refine all.trans ?_
  rw [thirty_pages, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide)]
  simp only [decide_true, Bool.true_and]; congr 1; omega

end Ruliology.CellularAutomata.Rule30BlockComputer
