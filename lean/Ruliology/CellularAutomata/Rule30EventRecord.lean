module

public import Ruliology.CellularAutomata.Rule30P2Bridge
public import Ruliology.CellularAutomata.Rule30ParametricStripCertificates
public import Ruliology.CellularAutomata.Rule30Window

/-!
# One record of births, survivals and deaths for every rational density of the center column

A claimed history of the single black cell may let the wrong old black cells survive, and nothing
else. Every white cell follows Rule 30, no two adjacent black cells both survive, every cell outside
`[-198, 131]` follows Rule 30, and every row has the number of black cells and the sum of their
positions that Rule 30 gives from the row before (`Passes`). The first 481 ticks are genuine
(`Claimed`).

The record of a history says, for each tick and each of the four events white to white, white to
black, black to white and black to black, how many cells had it and the sum of their positions
(`eventTally`).

* `one_record`: one record belongs to a claimed history for every infinite sequence of choices, and
  the center column shows the choices, block by block.
* `one_record_every_density`: that record belongs to a claimed history whose center is white from tick
  508 on and, for every fraction `a / q` with `0 < a ≤ q`, to one whose center is not eventually
  periodic and has density `a / q`.
* `one_record_decides_neither`: so the record leaves open whether the center is eventually periodic and
  whether its density is one half, the questions of `Problem1` and `Problem2`.

`Rule30Realization` reaches any center column by changing the initial row and keeping the rule. Here
the initial row is the single black cell, and the rule is relaxed at black cells of a fixed interval.
These are not Rule 30 histories. Nothing here says what the true center column does, and the common
record is not claimed to be the record of the true history.

Construction. The interval holds a strip of 5 cells and thirteen strips of 25 cells, all with a black
eastern cell. That cell hides the cell east of it, so the next state of a strip depends only on the
strip and the cell to its west. The first strip meets the true western neighbor. It keeps the number
of black cells but can put the sum of their positions up by 0, 1 or 2 (`pin_fair`). Nine strips run
through loops of nine ticks, one of them starting afresh on each tick, and the first move of a loop
takes 0, 1 or 2 off the sum as needed (`serve_first`). The other four strips carry the choices. In
each block one pair stays on a white center and the other visits a black one. The two pairs have the
same sum of origins, so exchanging them does not change the record (`swap_pairs`). The blocks get
longer, which gives the densities.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EventRecord

open Rule30Jen Rule30Realization Rule30Prize Rule30LeftAntiPeriod Rule30Window
open Rule30StripCertificates (stripStep testBit_stripStep stripStep_lt)
open Rule30ParametricStripCertificates (encAt_step)
open Rule30P2Bridge (sumTo sumTo_add sumTo_congr)

/-! ### Claimed steps and their records -/

/-- The sum of `f` over the `n` positions from `a` on. -/
def sumFrom (f : Int → Int) (a : Int) (n : Nat) : Int := sumTo (fun j => f (a + j)) n

/-- The number of black cells of the row `x` among `-(t + 1), …, t + 1`, and the sum of their
positions. -/
def tally (t : Nat) (x : Int → Bool) : Int × Int :=
  (sumFrom (fun i => (x i).toNat) (-(t + 1)) (2 * t + 3),
   sumFrom (fun i => i * (x i).toNat) (-(t + 1)) (2 * t + 3))

/-- A claimed step from the row `x` at tick `t` to the row `y`. White cells follow Rule 30, no two
adjacent black cells both stay black, every cell outside `[-198, 131]` follows Rule 30, and the
number of black cells and the sum of their positions are those of the true next row of `x`. -/
structure Passes (t : Nat) (x y : Int → Bool) : Prop where
  white : ∀ i, x i = false → y i = evol x 1 i
  apart : ∀ i, ¬(x i = true ∧ x (i + 1) = true ∧ y i = true ∧ y (i + 1) = true)
  outside : ∀ i, i < -198 ∨ 131 < i → y i = evol x 1 i
  tally_eq : tally t y = tally t (evol x 1)

/-- The number of cells that go from color `p` to color `q`, and the sum of their positions. -/
def eventTally (t : Nat) (x y : Int → Bool) (p q : Bool) : Int × Int :=
  tally t fun i => x i == p && y i == q

/-! ### Sums -/

private theorem sumFrom_congr {f g : Int → Int} {a : Int} {n : Nat}
    (h : ∀ j : Nat, j < n → f (a + j) = g (a + j)) : sumFrom f a n = sumFrom g a n :=
  sumTo_congr _ _ n h

private theorem sumFrom_add (f : Int → Int) (a : Int) (m n : Nat) :
    sumFrom f a (m + n) = sumFrom f a m + sumFrom f (a + m) n := by
  unfold sumFrom
  rw [sumTo_add]
  exact congrArg _ (sumTo_congr _ _ n fun j _ => congrArg f (by omega))

/-- Sums over `K` blocks of `w` cells. -/
private theorem sumFrom_blocks (f : Int → Int) (a : Int) (w : Nat) : ∀ K : Nat,
    sumFrom f a (w * K) = sumTo (fun k => sumFrom f (a + w * k) w) K
  | 0 => rfl
  | K + 1 => by
    rw [Nat.mul_succ, sumFrom_add, sumFrom_blocks f a w K, Int.natCast_mul]; rfl

/-- Two rows that agree outside `[-198, 131]` have the same tally if they have the same sums on it. -/
private theorem tally_window {x y : Int → Bool} {t : Nat} (ht : 481 ≤ t)
    (out : ∀ i, i < -198 ∨ 131 < i → x i = y i)
    (h0 : sumFrom (fun i => (x i).toNat) (-198) 330 = sumFrom (fun i => (y i).toNat) (-198) 330)
    (h1 : sumFrom (fun i => i * (x i).toNat) (-198) 330 =
      sumFrom (fun i => i * (y i).toNat) (-198) 330) : tally t x = tally t y := by
  have cut : ∀ f g : Int → Int, (∀ i, i < -198 ∨ 131 < i → f i = g i) →
      sumFrom f (-198) 330 = sumFrom g (-198) 330 →
      sumFrom f (-(t + 1)) (2 * t + 3) = sumFrom g (-(t + 1)) (2 * t + 3) := by
    intro f g ho hw
    have e1 : -((t : Int) + 1) + ((t - 197 : Nat) : Int) = -198 := by omega
    rw [show 2 * t + 3 = (t - 197) + (330 + (t - 130)) by omega, sumFrom_add, sumFrom_add g,
      sumFrom_add f, sumFrom_add g, e1, hw,
      sumFrom_congr (f := f) (g := g) (n := t - 197) fun j hj => ho _ (by omega),
      sumFrom_congr (f := f) (g := g) (n := t - 130) fun j hj => ho _ (by omega)]
  exact Prod.ext (cut _ _ (fun i h => by rw [out i h]) h0) (cut _ _ (fun i h => by rw [out i h]) h1)

/-! ### One strip -/

/-- The row `x` shows the bits of `X` on the `w` cells from `a` on, the western cell in bit `0`. -/
private def Shows (x : Int → Bool) (a : Int) (w X : Nat) : Prop :=
  ∀ j : Nat, j < w → x (a + j) = X.testBit j

/-- The number of black cells among `g 0, …, g (w - 1)`. -/
private def blacks (w : Nat) (g : Nat → Bool) : Int := sumTo (fun j => (g j).toNat) w

/-- The sum of the indices of those black cells. -/
private def moment (w : Nat) (g : Nat → Bool) : Int := sumTo (fun j => j * (g j).toNat) w

private theorem strip_sums {x : Int → Bool} {g : Nat → Bool} {a : Int} : ∀ {w : Nat},
    (∀ j : Nat, j < w → x (a + j) = g j) →
    sumFrom (fun i => (x i).toNat) a w = blacks w g ∧
    sumFrom (fun i => i * (x i).toNat) a w = a * blacks w g + moment w g
  | 0, _ => by simp [sumFrom, blacks, moment, sumTo]
  | w + 1, h => by
    have ih := strip_sums (w := w) fun j hj => h j (by omega)
    simp only [sumFrom, blacks, moment, sumTo, h w (by omega), Int.mul_add, Int.add_mul] at ih ⊢
    omega

/-- The cell east of a strip does not matter while the eastern cell of the strip is black. -/
private theorem stripStep_east {w X : Nat} (l z : Bool) (hX : X < 2 ^ w)
    (hb : X.testBit (w - 1) = true) : stripStep w l z X = stripStep w l true X := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < w
  · rw [testBit_stripStep w l z X hX k hk, testBit_stripStep w l true X hX k hk]
    by_cases h : k + 1 = w
    · rw [show k = w - 1 by omega, hb]; simp [rule]
    · rw [ite_eq_right h, ite_eq_right h]
  · have big : ∀ z, (stripStep w l z X).testBit k = false := fun z => Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (stripStep_lt w l z X) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [big, big]

private theorem evol_strip {x : Int → Bool} {a : Int} {w X : Nat} (hx : Shows x a w X)
    (hX : X < 2 ^ w) (hb : X.testBit (w - 1) = true) (j : Nat) (hj : j < w) :
    evol x 1 (a + j) = (stripStep w (x (a - 1)) true X).testBit j := by
  have h := encAt_step (x := x) (K := w) (t := 0) (j := a - 1) (r := X)
    ⟨hX, fun k hk => by rw [← hx k hk]; exact congrArg x (by omega)⟩
  rw [← stripStep_east _ (x (a - 1 + 1 + w)) hX hb]
  exact (congrArg (evol x 1) (by omega)).trans (h.2 j hj).symm

/-- A legal move `X → Y` of a strip of `w` cells with western neighbor `l` whose eastern cell stays
black. The number of black cells is right and the sum of their positions is too small by `d`. -/
private def Fair (w : Nat) (l : Bool) (X Y : Nat) (d : Int) : Prop :=
  (X < 2 ^ w ∧ X.testBit (w - 1) = true) ∧ Y.testBit (w - 1) = true ∧
  (∀ j < w, X.testBit j = false → Y.testBit j = (stripStep w l true X).testBit j) ∧
  ¬(l = true ∧ X.testBit 0 = true ∧ Y.testBit 0 = true) ∧
  (∀ j < w - 1, ¬(X.testBit j = true ∧ X.testBit (j + 1) = true ∧
    Y.testBit j = true ∧ Y.testBit (j + 1) = true)) ∧
  blacks w (Y.testBit ·) = blacks w ((stripStep w l true X).testBit ·) ∧
  moment w (Y.testBit ·) + d = moment w ((stripStep w l true X).testBit ·)

private instance (w : Nat) (l : Bool) (X Y : Nat) (d : Int) : Decidable (Fair w l X Y d) := by
  unfold Fair; infer_instance

private theorem fair_sums {x y : Int → Bool} {a : Int} {w X Y : Nat} {d : Int}
    (hx : Shows x a w X) (hy : Shows y a w Y) (h : Fair w (x (a - 1)) X Y d) :
    sumFrom (fun i => (y i).toNat) a w = sumFrom (fun i => (evol x 1 i).toNat) a w ∧
    sumFrom (fun i => i * (y i).toNat) a w + d = sumFrom (fun i => i * (evol x 1 i).toNat) a w := by
  obtain ⟨⟨hX, hb⟩, -, -, -, -, hc, hm⟩ := h
  have e := strip_sums (g := (Y.testBit ·)) hy
  have n := strip_sums (x := evol x 1) (evol_strip hx hX hb)
  refine ⟨by rw [e.1, n.1]; exact hc, ?_⟩
  rw [e.2, n.2, ← hm, ← hc]; omega

/-! ### Fourteen strips side by side -/

/-- The row `e` outside `[-198, 131]`, a strip `p` of five cells at its western end, then thirteen
strips `S 0, …, S 12` of 25 cells. -/
private def paint (e : Int → Bool) (p : Nat) (S : Nat → Nat) (i : Int) : Bool :=
  if i < -198 ∨ 131 < i then e i
  else if i < -193 then p.testBit (i + 198).toNat
  else (S ((i + 193).toNat / 25)).testBit ((i + 193).toNat % 25)

private theorem paint_out (e : Int → Bool) (p : Nat) (S : Nat → Nat) {i : Int}
    (h : i < -198 ∨ 131 < i) : paint e p S i = e i := by simp [paint, h]

private theorem paint_pin (e : Int → Bool) (p : Nat) (S : Nat → Nat) :
    Shows (paint e p S) (-198) 5 p := by
  intro j hj
  have h1 : ¬(-198 + (j : Int) < -198 ∨ 131 < -198 + (j : Int)) := by omega
  have h2 : -198 + (j : Int) < -193 := by omega
  have h3 : (-198 + (j : Int) + 198).toNat = j := by omega
  simp [paint, h1, h2, h3]

private theorem paint_strip (e : Int → Bool) (p : Nat) (S : Nat → Nat) {k : Nat} (hk : k < 13) :
    Shows (paint e p S) (-193 + 25 * k) 25 (S k) := by
  intro j hj
  have h1 : ¬(-193 + 25 * (k : Int) + j < -198 ∨ 131 < -193 + 25 * (k : Int) + j) := by omega
  have h2 : ¬(-193 + 25 * (k : Int) + j < -193) := by omega
  have h3 : (-193 + 25 * (k : Int) + j + 193).toNat / 25 = k := by omega
  have h4 : (-193 + 25 * (k : Int) + j + 193).toNat % 25 = j := by omega
  simp [paint, h1, h2, h3, h4]

private theorem locate {i : Int} (h : ¬(i < -198 ∨ 131 < i)) :
    (∃ j : Nat, j < 5 ∧ i = -198 + j) ∨
      ∃ k j : Nat, k < 13 ∧ j < 25 ∧ i = -193 + 25 * k + j := by
  by_cases h1 : i < -193
  · exact .inl ⟨(i + 198).toNat, by omega, by omega⟩
  · exact .inr ⟨(i + 193).toNat / 25, (i + 193).toNat % 25, by omega, by omega, by omega⟩

private theorem sum_strips (f : Int → Int) : sumFrom f (-198) 330 =
    sumFrom f (-198) 5 + sumTo (fun k => sumFrom f (-193 + 25 * k) 25) 13 := by
  rw [show 330 = 5 + 25 * 13 from rfl, sumFrom_add]
  exact congrArg _ (sumFrom_blocks f _ 25 13)

/-- Fair strips make a claimed step, if what the first strip adds to the sum of the positions is
taken off by the others. -/
private theorem passes_paint {t : Nat} (ht : 481 ≤ t) {e e' : Int → Bool} {p p' : Nat}
    {S S' : Nat → Nat} {D : Nat → Int} {d : Int} (hp : Fair 5 (e (-199)) p p' (-d))
    (hS : ∀ k < 13, Fair 25 true (S k) (S' k) (D k)) (hD : sumTo D 13 = d)
    (he : ∀ i, i < -198 ∨ 131 < i → e' i = evol (paint e p S) 1 i) :
    Passes t (paint e p S) (paint e' p' S') := by
  have l0 : paint e p S (-198 - 1) = e (-199) := paint_out e p S (by omega)
  have lk : ∀ k : Nat, k < 13 → paint e p S (-193 + 25 * (k : Int) - 1) = true := by
    intro k hk
    by_cases h : k = 0
    · subst h
      exact (paint_pin e p S 4 (by omega)).trans hp.1.2
    · rw [show -193 + 25 * (k : Int) - 1 = -193 + 25 * ((k - 1 : Nat) : Int) + ((24 : Nat) : Int)
        by omega, paint_strip e p S (k := k - 1) (by omega) 24 (by omega)]
      exact (hS _ (by omega)).1.2
  have hp' : Fair 5 (paint e p S (-198 - 1)) p p' (-d) := by rw [l0]; exact hp
  have hS' : ∀ k : Nat, k < 13 →
      Fair 25 (paint e p S (-193 + 25 * (k : Int) - 1)) (S k) (S' k) (D k) :=
    fun k hk => by rw [lk k hk]; exact hS k hk
  have out : ∀ i, i < -198 ∨ 131 < i → paint e' p' S' i = evol (paint e p S) 1 i := fun i h => by
    rw [paint_out e' p' S' h, he i h]
  have white : ∀ i, paint e p S i = false → paint e' p' S' i = evol (paint e p S) 1 i := by
    intro i hi
    by_cases h : i < -198 ∨ 131 < i
    · exact out i h
    rcases locate h with ⟨j, hj, rfl⟩ | ⟨k, j, hk, hj, rfl⟩
    · rw [paint_pin e' p' S' j hj, evol_strip (paint_pin e p S) hp.1.1 hp.1.2 j hj]
      exact hp'.2.2.1 j hj (by rw [← paint_pin e p S j hj]; exact hi)
    · have f := hS' k hk
      rw [paint_strip e' p' S' hk j hj, evol_strip (paint_strip e p S hk) f.1.1 f.1.2 j hj]
      exact f.2.2.1 j hj (by rw [← paint_strip e p S hk j hj]; exact hi)
  -- a cell that follows Rule 30 dies next to a black western neighbor
  have dies : ∀ i, paint e p S i = true → paint e p S (i + 1) = true →
      evol (paint e p S) 1 (i + 1) = false := by
    intro i h1 h2
    show rule (paint e p S (i + 1 - 1)) (paint e p S (i + 1)) _ = false
    rw [show i + 1 - 1 = i by omega, h1, h2]; rfl
  have sp := fair_sums (paint_pin e p S) (paint_pin e' p' S') hp'
  have ss := fun k hk => fair_sums (paint_strip e p S hk) (paint_strip e' p' S' hk) (hS' k hk)
  refine ⟨white, ?_, out, tally_window ht out ?_ ?_⟩
  · intro i ⟨h1, h2, h3, h4⟩
    by_cases h : i + 1 < -198 ∨ 131 < i + 1
    · have := dies i h1 h2
      rw [← out _ h, h4] at this; cases this
    rcases locate h with ⟨j, hj, e⟩ | ⟨k, j, hk, hj, e⟩
    · rw [e, paint_pin _ _ _ j hj] at h2 h4
      by_cases h0 : j = 0
      · subst h0
        rw [show i = -198 - 1 by omega] at h1
        exact hp'.2.2.2.1 ⟨h1, h2, h4⟩
      · rw [show i = -198 + ((j - 1 : Nat) : Int) by omega, paint_pin _ _ _ _ (by omega)] at h1 h3
        rw [show j = j - 1 + 1 by omega] at h2 h4
        exact hp.2.2.2.2.1 (j - 1) (by omega) ⟨h1, h2, h3, h4⟩
    · have f := hS k hk
      rw [e, paint_strip _ _ _ hk j hj] at h2 h4
      by_cases h0 : j = 0
      · subst h0; exact f.2.2.2.1 ⟨rfl, h2, h4⟩
      · rw [show i = -193 + 25 * (k : Int) + ((j - 1 : Nat) : Int) by omega,
          paint_strip _ _ _ hk _ (by omega)] at h1 h3
        rw [show j = j - 1 + 1 by omega] at h2 h4
        exact f.2.2.2.2.1 (j - 1) (by omega) ⟨h1, h2, h3, h4⟩
  · rw [sum_strips, sum_strips, sp.1]
    exact congrArg _ (sumTo_congr _ _ 13 fun k hk => (ss k hk).1)
  · rw [sum_strips, sum_strips]
    have run : ∀ n ≤ 13,
        sumTo (fun k => sumFrom (fun i => i * (paint e' p' S' i).toNat) (-193 + 25 * k) 25) n +
          sumTo D n =
        sumTo (fun k =>
          sumFrom (fun i => i * (evol (paint e p S) 1 i).toNat) (-193 + 25 * k) 25) n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have := ih (by omega)
        have := (ss n (by omega)).2
        simp only [sumTo]; omega
    have := run 13 (by omega)
    have := sp.2
    omega

/-! ### The moves -/

/-- The five western cells after a step, for each color of the cell outside. They stay in seven
states, the eastern cell stays black, and the number of black cells is right. -/
private def pinNext : Nat → Bool → Nat
  | 16, false => 24 | 16, true => 25 | 20, false => 22 | 20, true => 23 | 21, false => 21
  | 21, true => 20 | 22, false => 21 | 22, true => 20 | 23, false => 20 | 23, true => 16
  | 24, false => 20 | 24, true => 21 | 25, false => 23 | _, _ => 22

/-- By how much the sum of the positions is then too large. -/
private def pinOff : Nat → Bool → Nat
  | 22, _ => 1 | 23, false => 2 | 24, _ => 1 | 25, _ => 1 | _, _ => 0

/-- The seven states. -/
private def pins : List Nat := [16, 20, 21, 22, 23, 24, 25]

private theorem pin_fair : ∀ p ∈ pins, ∀ a, Fair 5 a p (pinNext p a) (-(pinOff p a : Int)) ∧
    pinNext p a ∈ pins ∧ pinOff p a < 3 := by decide +kernel

/-- Three loops of nine ticks from one state. The first move takes `d = 0, 1, 2` off the sum of the
positions, the others are exact. -/
private def serve (d ph : Nat) : Nat :=
  (([[31992062, 21259540, 24034743, 17469584, 26933753, 23219846, 20443850, 29642362, 19839890],
    [31992062, 21259538, 24034750, 17442064, 26967481, 24127630, 18378194, 28091486, 19644050],
    [31992062, 21253396, 24049079, 17442064, 26967481, 24127630, 18378194, 28091486, 19644050]
    ] : List (List Nat)).getD d []).getD ph 0

private theorem serve_first : ∀ d < 3, ∀ d' < 3, Fair 25 true (serve d 0) (serve d' 1) d' := by
  decide +kernel

private theorem serve_rest : ∀ d < 3, ∀ ph < 9, ph ≠ 0 →
    Fair 25 true (serve d ph) (serve d ((ph + 1) % 9)) 0 := by decide +kernel

/-- Position `j` of block `k` for a strip that stays: two states whose cell `18` is white. -/
private def stay (j : Nat) : Nat := if j % 2 = 0 then 30100444 else 20593235

/-- Position `j` of block `k`, of length `16 + 2 k`, for a strip that visits two states whose cell
`18` is black, stays there for `2 k` ticks and returns. -/
private def visit (k j : Nat) : Nat :=
  if j < 9 then ([30100444, 24262983, 21980972, 24197607, 19654172, 31603507, 18303438, 27623218,
    18688462] : List Nat).getD j 0
  else if j < 9 + 2 * k then if j % 2 = 1 then 27651698 else 18688462
  else ([27651698, 20466652, 31781447, 22748652, 21148963, 23500276, 20771111, 30100444] :
    List Nat).getD (j - (9 + 2 * k)) 0

/-- Position `j` of block `k` for a strip that visits if `c` holds and stays otherwise. -/
private def tile (c : Bool) (k j : Nat) : Nat := if c then visit k j else stay j

private theorem stay_fair (j : Nat) : Fair 25 true (stay j) (stay (j + 1)) 0 := by
  have h : Fair 25 true 30100444 20593235 0 ∧ Fair 25 true 20593235 30100444 0 := by decide +kernel
  unfold stay
  rcases (by omega : j % 2 = 0 ∧ (j + 1) % 2 = 1 ∨ j % 2 = 1 ∧ (j + 1) % 2 = 0) with ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp [a, b, h]

private theorem visit_fair (k j : Nat) (hj : j < 16 + 2 * k) :
    Fair 25 true (visit k j) (visit k (j + 1)) 0 := by
  have go : ∀ i < 8, Fair 25 true (visit 0 i) (visit 0 (i + 1)) 0 := by decide +kernel
  have back : ∀ i < 7, Fair 25 true (visit 0 (9 + i)) (visit 0 (9 + (i + 1))) 0 := by decide +kernel
  have mid : Fair 25 true 18688462 27651698 0 ∧ Fair 25 true 27651698 18688462 0 := by decide +kernel
  by_cases h1 : j < 8
  · have := go j h1
    simpa [visit, h1, show j < 9 by omega, show j + 1 < 9 by omega] using this
  by_cases h2 : 9 + 2 * k ≤ j
  · obtain ⟨i, rfl⟩ : ∃ i, j = 9 + 2 * k + i := ⟨j - (9 + 2 * k), by omega⟩
    have := back i (by omega)
    simpa [visit, show ¬(9 + 2 * k + i < 9) by omega, show ¬(9 + 2 * k + i + 1 < 9) by omega,
      show ¬(9 + i < 9) by omega, show 9 + 2 * k + i + 1 - (9 + 2 * k) = i + 1 by omega,
      show ¬(9 + 2 * k + i + 1 < 9 + 2 * k) by omega, show ¬(9 + 2 * k + i < 9 + 2 * k) by omega,
      show ¬(9 + (i + 1) < 9) by omega] using this
  -- the two black states alternate, on odd and even positions
  have b : ∀ i, 8 ≤ i → i ≤ 9 + 2 * k → visit k i = if i % 2 = 1 then 27651698 else 18688462 := by
    intro i h3 h4
    by_cases h5 : i = 8
    · subst h5; rfl
    by_cases h6 : i = 9 + 2 * k
    · subst h6
      simp [visit, show ¬(9 + 2 * k < 9) by omega, show (9 + 2 * k) % 2 = 1 by omega]
    · simp [visit, show ¬(i < 9) by omega, show i < 9 + 2 * k by omega]
  rw [b j (by omega) (by omega), b (j + 1) (by omega) (by omega)]
  rcases (by omega : j % 2 = 0 ∧ (j + 1) % 2 = 1 ∨ j % 2 = 1 ∧ (j + 1) % 2 = 0) with ⟨u, v⟩ | ⟨u, v⟩ <;>
    simp [u, v, mid]

private theorem tile_fair (c : Bool) (k j : Nat) (hj : j < 16 + 2 * k) :
    Fair 25 true (tile c k j) (tile c k (j + 1)) 0 := by
  cases c
  · exact stay_fair j
  · exact visit_fair k j hj

private theorem tile_start (c : Bool) (k : Nat) : tile c k 0 = 30100444 := by cases c <;> rfl

private theorem tile_end (c : Bool) (k : Nat) : tile c k (16 + 2 * k) = 30100444 := by
  cases c
  · simp [tile, stay, show (16 + 2 * k) % 2 = 0 by omega]
  · simp [tile, visit, show ¬(16 + 2 * k < 9) by omega, show ¬(16 + 2 * k < 9 + 2 * k) by omega,
      show 16 + 2 * k - (9 + 2 * k) = 7 by omega]

/-! ### The schedule -/

/-- The block and the position in it, `u` ticks after the first block starts. -/
private def pos : Nat → Nat × Nat
  | 0 => (0, 0)
  | u + 1 =>
    if (pos u).2 + 1 = 16 + 2 * (pos u).1 then ((pos u).1 + 1, 0) else ((pos u).1, (pos u).2 + 1)

private theorem pos_lt : ∀ u, (pos u).2 < 16 + 2 * (pos u).1
  | 0 => by decide
  | u + 1 => by
    have := pos_lt u
    simp only [pos]; split <;> simp <;> omega

/-- The strip at tick `u` that visits in block `k` when `b k` holds. -/
private def path (b : Nat → Bool) (u : Nat) : Nat := tile (b (pos u).1) (pos u).1 (pos u).2

private theorem path_succ (b : Nat → Bool) (u : Nat) :
    path b (u + 1) = tile (b (pos u).1) (pos u).1 ((pos u).2 + 1) := by
  unfold path
  simp only [pos]
  split
  · next h => rw [h, tile_end]; exact tile_start _ _
  · rfl

/-- The turn of the strip `k`, one of `0, …, 5, 10, 11, 12`. -/
private def job (k : Nat) : Nat := if k < 6 then k else k - 4

/-- The thirteen strips at tick `u`: `7, 8` follow `A`, `6, 9` follow `B`, the others take turns in
the loops chosen by `m`. -/
private def strips (m : Nat → Nat) (u A B k : Nat) : Nat :=
  if k = 7 ∨ k = 8 then A else if k = 6 ∨ k = 9 then B else serve (m (job k)) ((u + 9 - job k) % 9)

/-- What strip `k` takes off the sum of the positions at tick `u`. -/
private def share (u d k : Nat) : Int :=
  if k = 7 ∨ k = 8 then 0 else if k = 6 ∨ k = 9 then 0 else if job k = u % 9 then d else 0

private theorem share_total (u d : Nat) : sumTo (share u d) 13 = d := by
  rcases (by omega : u % 9 = 0 ∨ u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 3 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨
    u % 9 = 6 ∨ u % 9 = 7 ∨ u % 9 = 8) with h | h | h | h | h | h | h | h | h <;>
  simp [sumTo, share, job, h]

private theorem strips_fair {m : Nat → Nat} (hm : ∀ j, m j < 3) {u d A A' B B' : Nat} (hd : d < 3)
    (hA : Fair 25 true A A' 0) (hB : Fair 25 true B B' 0) (k : Nat) (hk : k < 13) :
    Fair 25 true (strips m u A B k) (strips (fun j => if j = u % 9 then d else m j) (u + 1) A' B' k)
      (share u d k) := by
  unfold strips share
  by_cases h1 : k = 7 ∨ k = 8
  · simpa [h1] using hA
  by_cases h2 : k = 6 ∨ k = 9
  · simpa [h1, h2] using hB
  have hj : job k < 9 := by unfold job; split <;> omega
  simp only [h1, h2, ite_false]
  by_cases h3 : job k = u % 9
  · rw [ite_eq_left h3, ite_eq_left h3, show (u + 9 - job k) % 9 = 0 by omega,
      show (u + 1 + 9 - job k) % 9 = 1 by omega]
    exact serve_first _ (hm _) _ hd
  · rw [ite_eq_right h3, ite_eq_right h3,
      show (u + 1 + 9 - job k) % 9 = ((u + 9 - job k) % 9 + 1) % 9 by omega]
    exact serve_rest _ (hm _) _ (by omega) (by omega)

/-! ### The start: 481 genuine ticks and 27 more -/

/-- The row whose cell `i` is bit `i + 509` of `m`, as in `Rule30Window.row 509`. -/
private def shown (m : Nat) (i : Int) : Bool :=
  if i < -509 then false else m.testBit (i + 509).toNat

private theorem shown_at (m n : Nat) {i : Int} (h : i = (n : Int) - 509) : shown m i = m.testBit n := by
  subst h
  rw [shown, ite_eq_right (by omega), show ((n : Int) - 509 + 509).toNat = n by omega]

private theorem shown_out {m : Nat} {i : Int} (h : i < -509) : shown m i = false := ite_eq_left h

private theorem cell_shown {t : Nat} (ht : t ≤ 509) : cell t = shown (row 509 t) := by
  funext i
  by_cases h : i < -509
  · rw [shown_out h, cell_eq_false_of_lt t i (by omega)]
  · rw [shown_at _ (i + 509).toNat (by omega), row_testBit 509 t ht]
    exact congrArg _ (by omega)

private theorem evol_shown {m : Nat} (h0 : m.testBit 0 = false) :
    evol (shown m) 1 = shown (stepRow m) := by
  funext i
  show rule (shown m (i - 1)) (shown m i) (shown m (i + 1)) = _
  by_cases h : i < -509
  · have : shown m (i + 1) = false := by
      by_cases h' : i + 1 < -509
      · exact shown_out h'
      · rw [shown_at m 0 (by omega), h0]
    rw [shown_out h, shown_out (m := m) (show i - 1 < -509 by omega), shown_out h, this]; rfl
  obtain ⟨n, hn⟩ : ∃ n : Nat, i = (n : Int) - 509 := ⟨(i + 509).toNat, by omega⟩
  rw [shown_at (stepRow m) n hn, shown_at m n hn, shown_at m (n + 1) (i := i + 1) (by omega)]
  cases n with
  | zero =>
    rw [shown_out (m := m) (show i - 1 < -509 by omega)]
    simp [stepRow, rule, -Nat.testBit_zero]
  | succ n =>
    rw [shown_at m n (i := i - 1) (by omega)]
    simp [stepRow, rule, Nat.testBit_shiftLeft, Nat.add_comm 1]

/-- The cells `-198, …, 131` at ticks `482, …, 508`, the western cell in the lowest bit. -/
private def entry : List Nat := [
    0x2b1cc4528b614996d285ec63eaaa5b05627a42959f674c75b36dc2f4537d128d3e8ecc74e94b692f059,
    0x29a76eded9337ef25ecca2952aabc98d378be6e5751c76949d28a496dd05bed8e8d276c3af7a2fca8d7,
    0x2e9d48504fdc281f9277b6f5eaa27f59c4d85c9c55a6d467f5edbff25488948d2d5f94648a0b453ad90,
    0x22e57cd8b90a6c20ff9404548a97a9472f4c97e6d4ba569c8420845f97ddf7d9e51176bfdb1a6cea979,
    0x369c27952f9bca5128e60ed7daf50e6de53b749a572bd2e7ce71ce8a7081108e9dba54088ab3a72af17,
    0x22ea5d75c8e93bdbed3d14428a1593a51ce917ebd1e85cb933aa78d9d9c3b9da612bd61dda9e3ce29b0,
    0x364bc8553d4ee85084e5b6e6db34fcbdb70eb2a04b2cc72fed29cd969724874bd3e29528926b4736e99,
    0x25f27cd1e5788cd9cf3d20ba4ad32ba105949eb0f9e769c489ee74f2f5df4d788e96f5edffaa2dd48f6,
    0x394dcb9a9c4ddb4f30e5f18bfa9ee2b38cf7e289a65c4f2fd729972c5142790dd2f2140815236457d14,
    0x2e743af2eaf14a3ae93d0a594274969d539096debbc6f1c494ef65eadb678f985caf361c35f65ec29b6,
    0x23c6489caa4b7b624ee59bcf6797f2e55cf9f284286a5a2f77a458aa511cd26cd385e52a605394a6e94,
    0x346bfdf3abf84a37ba9c71791a701cbd170e4ece6cabd348543ecdabdba75fab5e48bdebb0dee79caf6,
    0x26c2041d0a44fb4528769a57b3982785a595f4b9a7a15d7cd66430aa911d122a4bb5a42899423973854,
    0x3a670e349beb496dec94f3c49e745ccd3cf127971d33444b93be59aafba5bf6bf2a53e6def674e5e4d7,
    0x29d89b53eaa93f4147f72d2f739697b9cb4bdce5a5ee6ef2fca58e2a909d290a1c9de5c0a23a758bf94,
    0x2755f25e828fea2328a4e8e94e7474a73a3a539d1d29c08ea73cd36af9e5ef9b33745c61b74b9552177,
    0x3d051fd444d14b75edbf2d2f739697b9cb4bdce5a5ee61d2b9e39d42571908e9ee1696b2917a755f254,
    0x288ca296ef5b78548484e8e94e7474a73a3a539d1d29d34e2734e567d1af9d2e2332f4aefa4bd051fd7,
    0x2dd7b6f0a2510cd7cfcf2d2f739697b9cb4bdce5a5ee5e795de7b85a5a8a65e975dc97a0a3fa88ca290,
    0x21521219b7db9b127434e8e94e7474a73a3a539d1d29d1c708b88ccbd2dbd92f4147f5119452dd7b6f9,
    0x335f3f370288e9bf96572d2f739697b9cb4bdce5a5ee5a699da5d7725e828fea232895baf6de1521216,
    0x2c49d0d186dd2e2273d4e8e94e7474a73a3a539d1d29cbaee4bd051fd446512b75edf42a424335f3f34,
    0x26fe595aca45e975dc972d2f739697b9cb4bdce5a5ee7a0a3fa88ca296ebdbe85128866be7e6c49d0d7,
    0x3889cf52bbe92f4147f4e8e94e7474a73a3a539d1d29d119452dd7b6f0a2510cdbedcd893a1a6fe5950,
    0x25d7725e828fea2328a72d2f739697b9cb4bdce5a5ee5baf6de1521219b7db9b814474dfcb2b889cf59,
    0x3d051fd446512b75edbce8e94e7474a73a3a539d1d29c2a424335f3f370288e8c36e971139ea5d77257,
    0x2889a296ebdbe85484872d2f739697b9cb4bdce5a5ee66be7e6c49d0d186dd2d6522f4baee4bd051fd4]

/-- The claimed rows at ticks `481, …, 508`: those cells, and Rule 30 elsewhere. -/
private def begin : Nat → Nat
  | 0 => row 509 481
  | s + 1 => stepRow (begin s) ^^^
      ((((stepRow (begin s) >>> 311) % 2 ^ 330) ^^^ entry.getD s 0) <<< 311)

/-- The `w` ones from bit `s` on. -/
private def ones (w s : Nat) : Nat := (2 ^ w - 1) <<< s

/-- What is checked at each of the 27 steps: errors only at old black cells of `[-198, 131]`, no two
adjacent survivors, and the two sums over that interval. -/
private def Good (s : Nat) : Prop :=
  let x := begin s; let y := begin (s + 1); let z := stepRow x; let k := x &&& y
  x.testBit 0 = false ∧ (y ^^^ z) &&& (x &&& ones 330 311) = y ^^^ z ∧ k &&& (k <<< 1) = 0 ∧
  sumFrom (fun i => (shown y i).toNat) (-198) 330 = sumFrom (fun i => (shown z i).toNat) (-198) 330 ∧
  sumFrom (fun i => i * (shown y i).toNat) (-198) 330 =
    sumFrom (fun i => i * (shown z i).toNat) (-198) 330

private instance (s : Nat) : Decidable (Good s) := by unfold Good; infer_instance

private theorem all_good : ∀ s < 27, Good s := by decide +kernel

private theorem passes_begin (s : Nat) (hs : s < 27) :
    Passes (481 + s) (shown (begin s)) (shown (begin (s + 1))) := by
  obtain ⟨h0, he, hk, hc, hm⟩ := all_good s hs
  have ev := evol_shown h0
  -- a wrong cell was black and lies in the interval
  have err : ∀ i, shown (begin (s + 1)) i ≠ shown (stepRow (begin s)) i →
      shown (begin s) i = true ∧ -198 ≤ i ∧ i ≤ 131 := by
    intro i h
    by_cases o : i < -509
    · exact absurd ((shown_out o).trans (shown_out o).symm) h
    obtain ⟨n, hn⟩ : ∃ n : Nat, i = (n : Int) - 509 := ⟨(i + 509).toNat, by omega⟩
    rw [shown_at _ n hn, shown_at _ n hn] at h
    have hb := congrArg (Nat.testBit · n) he
    have hx : (begin (s + 1) ^^^ stepRow (begin s)).testBit n = true := by
      rw [Nat.testBit_xor]; simpa using h
    simp only [ones, Nat.testBit_and, hx, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨by rw [shown_at _ n hn]; exact hb.1, by omega, by omega⟩
  have right : ∀ i, ¬(shown (begin s) i = true ∧ -198 ≤ i ∧ i ≤ 131) →
      shown (begin (s + 1)) i = evol (shown (begin s)) 1 i := fun i h => by
    rw [ev]; exact Decidable.byContradiction fun n => h (err i n)
  have out : ∀ i, i < -198 ∨ 131 < i → shown (begin (s + 1)) i = evol (shown (begin s)) 1 i :=
    fun i h => right i (by omega)
  refine ⟨fun i h => right i (by simp [h]), ?_, out, tally_window (by omega) out ?_ ?_⟩
  · intro i ⟨h1, h2, h3, h4⟩
    have o : ¬ i < -509 := fun h => by rw [shown_out h] at h1; cases h1
    obtain ⟨n, hn⟩ : ∃ n : Nat, i = (n : Int) - 509 := ⟨(i + 509).toNat, by omega⟩
    rw [shown_at _ n hn] at h1 h3
    rw [shown_at _ (n + 1) (by omega)] at h2 h4
    have := congrArg (Nat.testBit · (n + 1)) hk
    simp [Nat.testBit_shiftLeft, h1, h2, h3, h4] at this
  · rw [ev]; exact hc
  · rw [ev]; exact hm

/-! ### The histories -/

/-- What all the histories share: the row outside, the western strip, and the loops in use. -/
private structure Core where
  ext : Int → Bool
  pin : Nat
  mem : Nat → Nat

private def core : Nat → Core
  | 0 => ⟨shown (begin 27), 20,
      fun j => if j = 2 ∨ j = 3 ∨ j = 7 then 1 else if j = 8 then 2 else 0⟩
  | u + 1 =>
    let c := core u
    ⟨evol (paint c.ext c.pin (strips c.mem u 30100444 30100444)) 1, pinNext c.pin (c.ext (-199)),
      fun j => if j = u % 9 then pinOff c.pin (c.ext (-199)) else c.mem j⟩

private theorem core_ok : ∀ u, (core u).pin ∈ pins ∧ ∀ j, (core u).mem j < 3
  | 0 => ⟨by decide, fun j => by
      show (if j = 2 ∨ j = 3 ∨ j = 7 then 1 else if j = 8 then 2 else 0) < 3
      split
      · decide
      · split <;> decide⟩
  | u + 1 => by
    obtain ⟨h1, h2⟩ := core_ok u
    have := pin_fair _ h1 ((core u).ext (-199))
    refine ⟨this.2.1, fun j => ?_⟩
    show (if j = u % 9 then _ else (core u).mem j) < 3
    split
    · exact this.2.2
    · exact h2 j

/-- The row `u` ticks after 508, for the choices `b`. -/
private def late (b : Nat → Bool) (u : Nat) : Int → Bool :=
  paint (core u).ext (core u).pin (strips (core u).mem u (path b u) (path (fun k => !b k) u))

private theorem path_fair (b : Nat → Bool) (u : Nat) : Fair 25 true (path b u) (path b (u + 1)) 0 := by
  rw [path_succ]; exact tile_fair _ _ _ (pos_lt u)

private theorem late_passes (b : Nat → Bool) (u : Nat) :
    Passes (508 + u) (late b u) (late b (u + 1)) := by
  obtain ⟨h1, h2⟩ := core_ok u
  have hp := pin_fair _ h1 ((core u).ext (-199))
  refine passes_paint (by omega) hp.1 (strips_fair h2 hp.2.2 (path_fair b u) (path_fair _ u))
    (share_total u _) fun i hi => ?_
  -- cells outside do not see the tiles
  have near : ∀ j, j ≤ -198 ∨ 131 ≤ j → paint (core u).ext (core u).pin
      (strips (core u).mem u 30100444 30100444) j = late b u j := by
    intro j hj
    by_cases o : j < -198 ∨ 131 < j
    · rw [late, paint_out _ _ _ o, paint_out _ _ _ o]
    rcases (by omega : j = -198 ∨ j = 131) with rfl | rfl <;> rfl
  show rule _ _ _ = rule _ _ _
  simp only [evol]
  rw [near _ (by omega), near _ (by omega), near _ (by omega)]; rfl

private theorem late_zero (b : Nat → Bool) : late b 0 = shown (begin 27) := by
  funext i
  by_cases h : i < -198 ∨ 131 < i
  · exact paint_out _ _ _ h
  have key : ∀ n < 330, paint (fun _ => false) 20 (strips (core 0).mem 0 30100444 30100444)
      (-198 + (n : Nat)) = shown (begin 27) (-198 + (n : Nat)) := by decide +kernel
  have := key (i + 198).toNat (by omega)
  rw [show -198 + (((i + 198).toNat : Nat) : Int) = i by omega] at this
  rw [← this]
  have e : ∀ c : Nat → Bool, path c 0 = 30100444 := fun c => tile_start _ _
  simp only [late, e, paint, h, ite_false]; rfl

/-- The claimed history for the choices `b`. -/
private def history (b : Nat → Bool) (t : Nat) : Int → Bool :=
  if t ≤ 481 then cell t else if t < 508 then shown (begin (t - 481)) else late b (t - 508)

private theorem history_late (b : Nat → Bool) (u : Nat) : history b (508 + u) = late b u := by
  simp only [history, show ¬ 508 + u ≤ 481 by omega, show ¬ 508 + u < 508 by omega, ite_false,
    show 508 + u - 508 = u by omega]

/-- Up to tick 508 the choices play no part. -/
private theorem history_begin (b : Nat → Bool) {s : Nat} (hs : s ≤ 27) :
    history b (481 + s) = shown (begin s) := by
  by_cases h : s = 0
  · subst h; exact cell_shown (by omega)
  by_cases h' : s = 27
  · subst h'; exact late_zero b
  · simp only [history, show ¬ 481 + s ≤ 481 by omega, show 481 + s < 508 by omega, ite_true,
      ite_false, show 481 + s - 481 = s by omega]

private theorem passes_true (t : Nat) (x : Int → Bool) : Passes t x (evol x 1) where
  white _ _ := rfl
  apart i := by
    rintro ⟨h1, h2, -, h4⟩
    have : evol x 1 (i + 1) = rule (x (i + 1 - 1)) (x (i + 1)) (x (i + 1 + 1)) := rfl
    rw [this, show i + 1 - 1 = i by omega, h1, h2] at h4; cases h4
  outside _ _ := rfl
  tally_eq := rfl

private theorem history_genuine (b : Nat → Bool) {t : Nat} (ht : t < 481) :
    history b (t + 1) = evol (history b t) 1 := by
  simp only [history, show t ≤ 481 by omega, show t + 1 ≤ 481 by omega, ite_true]; rfl

private theorem history_passes (b : Nat → Bool) (t : Nat) :
    Passes t (history b t) (history b (t + 1)) := by
  by_cases h1 : t < 481
  · rw [history_genuine b h1]; exact passes_true _ _
  by_cases h2 : t < 508
  · obtain ⟨s, rfl⟩ : ∃ s, t = 481 + s := ⟨t - 481, by omega⟩
    rw [Nat.add_assoc, history_begin b (by omega), history_begin b (by omega)]
    exact passes_begin s (by omega)
  · obtain ⟨u, rfl⟩ : ∃ u, t = 508 + u := ⟨t - 508, by omega⟩
    rw [Nat.add_assoc, history_late, history_late]; exact late_passes b u

private theorem history_white (b : Nat → Bool) : ∀ (t : Nat) (i : Int),
    i < -(t : Int) ∨ (t : Int) < i → history b t i = false
  | 0, i, h => by show decide (i = 0) = false; simp; omega
  | t + 1, i, h => by
    have e : history b (t + 1) i = evol (history b t) 1 i := by
      by_cases h1 : t < 481
      · rw [history_genuine b h1]
      · exact (history_passes b t).outside i (by omega)
    rw [e]
    show rule (history b t (i - 1)) (history b t i) (history b t (i + 1)) = false
    rw [history_white b t _ (by omega), history_white b t _ (by omega),
      history_white b t _ (by omega)]
    rfl

/-! ### One record -/

/-- The cells that go from color `p` to color `q` between two rows made of strips. -/
private def event (p q : Bool) (e e' : Int → Bool) (c c' : Nat) (S S' : Nat → Nat) (i : Int) : Bool :=
  paint e c S i == p && paint e' c' S' i == q

/-- What one strip gives to a record. -/
private theorem event_strip (p q : Bool) (e e' : Int → Bool) (c c' : Nat) (S S' : Nat → Nat) {k : Nat}
    (hk : k < 13) :
    sumFrom (fun i => (event p q e e' c c' S S' i).toNat) (-193 + 25 * k) 25 =
      blacks 25 (fun j => (S k).testBit j == p && (S' k).testBit j == q) ∧
    sumFrom (fun i => i * (event p q e e' c c' S S' i).toNat) (-193 + 25 * k) 25 =
      (-193 + 25 * k) * blacks 25 (fun j => (S k).testBit j == p && (S' k).testBit j == q) +
        moment 25 (fun j => (S k).testBit j == p && (S' k).testBit j == q) :=
  strip_sums fun j hj => by
    rw [event, paint_strip e c S hk j hj, paint_strip e' c' S' hk j hj]

/-- Exchanging the strips `7, 8` with the strips `6, 9` does not change the record: the two pairs
have the same sum of origins. -/
private theorem swap_pairs {t : Nat} (ht : 481 ≤ t) (p q : Bool) (e e' : Int → Bool) (c c' : Nat)
    (m m' : Nat → Nat) (u u' A A' B B' : Nat) :
    eventTally t (paint e c (strips m u A B)) (paint e' c' (strips m' u' A' B')) p q =
    eventTally t (paint e c (strips m u B A)) (paint e' c' (strips m' u' B' A')) p q := by
  have west : ∀ i, i < -193 ∨ 131 < i →
      event p q e e' c c' (strips m u A B) (strips m' u' A' B') i =
      event p q e e' c c' (strips m u B A) (strips m' u' B' A') i := by
    intro i h
    by_cases o : i < -198 ∨ 131 < i
    · simp only [event, paint, o, ite_true]
    · simp only [event, paint, o, show i < -193 by omega, ite_true, ite_false]
  have ss := fun S S' k hk => event_strip p q e e' c c' S S' (k := k) hk
  refine tally_window (x := event p q e e' c c' _ _) (y := event p q e e' c c' _ _) ht
    (fun i h => west i (by omega)) ?_ ?_
  · have five : sumFrom (fun i => (event p q e e' c c' (strips m u A B) (strips m' u' A' B') i).toNat)
        (-198) 5 = sumFrom (fun i =>
          (event p q e e' c c' (strips m u B A) (strips m' u' B' A') i).toNat) (-198) 5 :=
      sumFrom_congr fun j hj => by rw [west _ (by omega)]
    rw [sum_strips, sum_strips, sumTo_congr _ _ 13 fun k hk => (ss _ _ k hk).1,
      sumTo_congr _ _ 13 fun k hk => (ss _ _ k hk).1, five]
    simp [sumTo, strips]; omega
  · have five : sumFrom (fun i => i *
        (event p q e e' c c' (strips m u A B) (strips m' u' A' B') i).toNat) (-198) 5 =
        sumFrom (fun i => i *
          (event p q e e' c c' (strips m u B A) (strips m' u' B' A') i).toNat) (-198) 5 :=
      sumFrom_congr fun j hj => by rw [west _ (by omega)]
    rw [sum_strips, sum_strips, sumTo_congr _ _ 13 fun k hk => (ss _ _ k hk).2,
      sumTo_congr _ _ 13 fun k hk => (ss _ _ k hk).2, five]
    simp [sumTo, strips]; omega

private theorem late_record (b : Nat → Bool) (u : Nat) (p q : Bool) :
    eventTally (508 + u) (late b u) (late b (u + 1)) p q =
    eventTally (508 + u) (late (fun _ => true) u) (late (fun _ => true) (u + 1)) p q := by
  unfold late
  simp only [path_succ]
  simp only [path]
  cases b (pos u).1
  · exact swap_pairs (by omega) p q _ _ _ _ _ _ _ _ _ _ _ _
  · rfl

private theorem history_record (b : Nat → Bool) (t : Nat) (p q : Bool) :
    eventTally t (history b t) (history b (t + 1)) p q =
    eventTally t (history (fun _ => true) t) (history (fun _ => true) (t + 1)) p q := by
  have same : ∀ s, s ≤ 508 → history b s = history (fun _ => true) s := by
    intro s hs
    by_cases h : s ≤ 481
    · simp only [history, h, ite_true]
    · obtain ⟨r, rfl⟩ : ∃ r, s = 481 + r := ⟨s - 481, by omega⟩
      rw [history_begin b (by omega), history_begin _ (by omega)]
  by_cases h : t < 508
  · rw [same t (by omega), same (t + 1) (by omega)]
  · obtain ⟨u, rfl⟩ : ∃ u, t = 508 + u := ⟨t - 508, by omega⟩
    rw [Nat.add_assoc]
    simp only [history_late]; exact late_record b u p q

/-! ### The center -/

/-- The center at ticks `0, …, 15 + 2 k` of a visiting block: `8 + 2 k` of these cells are black. -/
def word (k j : Nat) : Bool :=
  j == 2 || (decide (6 ≤ j) && decide (j ≤ 9 + 2 * k)) || j == 11 + 2 * k || decide (14 + 2 * k ≤ j)

private theorem tile_center (c : Bool) (k j : Nat) (hj : j < 16 + 2 * k) :
    (tile c k j).testBit 18 = (c && word k j) := by
  cases c
  · rw [Bool.false_and]; unfold tile stay; simp only [Bool.false_eq_true, ite_false]
    split <;> decide
  show (visit k j).testBit 18 = _
  by_cases h1 : j < 9
  · have := (by decide : ∀ i < 9, (visit 0 i).testBit 18 = (i == 2 || decide (6 ≤ i))) j h1
    simp only [visit, h1, ite_true] at this ⊢
    rw [this]; simp only [word, Bool.true_and, show j ≤ 9 + 2 * k by omega,
      show ¬ 14 + 2 * k ≤ j by omega, show (j == 11 + 2 * k) = false by simp; omega]; simp
  by_cases h2 : j < 9 + 2 * k
  · have : word k j = true := by simp [word, show 6 ≤ j by omega, show j ≤ 9 + 2 * k by omega]
    rw [this]; simp only [visit, h1, h2, ite_true, ite_false]; split <;> decide
  · obtain ⟨i, rfl⟩ : ∃ i, j = 9 + 2 * k + i := ⟨j - (9 + 2 * k), by omega⟩
    have h := (by decide : ∀ i < 7, (([27651698, 20466652, 31781447, 22748652, 21148963, 23500276,
      20771111, 30100444] : List Nat).getD i 0).testBit 18 = (i == 0 || i == 2 || decide (5 ≤ i)))
      i (by omega)
    simp only [visit, h1, h2, ite_false, show 9 + 2 * k + i - (9 + 2 * k) = i by omega, h, word,
      Bool.true_and]
    rw [Bool.eq_iff_iff]; simp; omega

private theorem pos_in {k n : Nat} (h : pos n = (k, 0)) :
    ∀ j, j < 16 + 2 * k → pos (n + j) = (k, j)
  | 0, _ => h
  | j + 1, hj => by
    show (if (pos (n + j)).2 + 1 = 16 + 2 * (pos (n + j)).1 then ((pos (n + j)).1 + 1, 0)
      else ((pos (n + j)).1, (pos (n + j)).2 + 1)) = _
    rw [pos_in h j (by omega)]; simp only [show ¬ j + 1 = 16 + 2 * k by omega, ite_false]

private theorem pos_block : ∀ k, pos (k * (k + 15)) = (k, 0)
  | 0 => rfl
  | k + 1 => by
    have e : (k + 1) * (k + 1 + 15) = k * (k + 15) + (15 + 2 * k) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have h := pos_in (pos_block k) (15 + 2 * k) (by omega)
    rw [e]; show (if (pos _).2 + 1 = 16 + 2 * (pos _).1 then _ else _) = _
    rw [h]; simp only [show 15 + 2 * k + 1 = 16 + 2 * k by omega, ite_true]

/-- A stream made of blocks `k = 0, 1, …` of length `16 + 2 k` from tick 508 on, block `k` showing
`word k` if `b k` holds and white otherwise. -/
def Blocks (b f : Nat → Bool) : Prop :=
  ∀ k j, j < 16 + 2 * k → f (508 + k * (k + 15) + j) = (b k && word k j)

private theorem history_center (b : Nat → Bool) : Blocks b fun t => history b t 0 := by
  intro k j hj
  show history b (508 + k * (k + 15) + j) 0 = _
  rw [Nat.add_assoc, history_late, ← tile_center (b k) k j hj]
  refine (paint_strip _ _ (strips (core (k * (k + 15) + j)).mem (k * (k + 15) + j)
    (path b (k * (k + 15) + j)) (path (fun k => !b k) (k * (k + 15) + j)))
    (k := 7) (by omega) 18 (by omega)).trans ?_
  show (path b (k * (k + 15) + j)).testBit 18 = _
  rw [path, pos_in (pos_block k) j hj]

/-- A claimed history of the single black cell: 481 genuine ticks, white outside the light cone, and
claimed steps throughout, with record `R`. -/
structure Claimed (R : Nat → Bool → Bool → Int × Int) (u : Nat → Int → Bool) : Prop where
  genuine : ∀ t, t ≤ 481 → u t = cell t
  cone : ∀ (t : Nat) (i : Int), i < -(t : Int) ∨ (t : Int) < i → u t i = false
  passes : ∀ t, Passes t (u t) (u (t + 1))
  events : ∀ t p q, eventTally t (u t) (u (t + 1)) p q = R t p q

/-- One record `R` belongs to a claimed history for every sequence `b` of choices. In block `k`, which
lasts `16 + 2 k` ticks, its center shows `word k` if `b k` holds and is white otherwise. -/
theorem one_record : ∃ R : Nat → Bool → Bool → Int × Int, ∀ b : Nat → Bool,
    ∃ u, Claimed R u ∧ Blocks b fun t => u t 0 :=
  ⟨_, fun b => ⟨history b, ⟨fun t ht => by simp only [history, ht, ite_true], history_white b,
    history_passes b, history_record b⟩, history_center b⟩⟩

/-! ### Density and periodicity of the center -/

/-- The black cells of `f` have limiting frequency `a / q`. For `1 / 2` this is `HalfDensity`. -/
def Density (f : Nat → Bool) (a q : Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (q * (blackCountFor f n : Int) - a * n).natAbs ≤ n

private theorem density_half (f : Nat → Bool) : Density f 1 2 ↔ HalfDensity f := by
  simp only [Density, HalfDensity, Int.natCast_one, Int.one_mul]; exact Iff.rfl

/-- The visits for frequency `a / q`: visit when the remainder of `k a` by `q` wraps round. -/
private def choice (a q k : Nat) : Bool := decide (q ≤ k * a % q + a)

private theorem remainder_succ {a q : Nat} (h0 : 0 < a) (h : a ≤ q) (k : Nat) :
    (k + 1) * a % q + (if choice a q k then q else 0) = k * a % q + a := by
  have h1 := Nat.mod_lt (k * a) (show 0 < q by omega)
  have e : (k + 1) * a % q = (k * a % q + a) % q := by rw [Nat.succ_mul, Nat.mod_add_mod]
  rw [e]; unfold choice
  by_cases c : q ≤ k * a % q + a
  · rw [Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)]; simp [c]
  · rw [Nat.mod_eq_of_lt (by omega)]; simp [c]

private theorem count_const {f : Nat → Bool} {n : Nat} {c : Bool} : ∀ m, (∀ j, j < m → f (n + j) = c) →
    blackCountFor f (n + m) = blackCountFor f n + if c then m else 0
  | 0, _ => by simp
  | m + 1, h => by
    rw [← Nat.add_assoc, blackCountFor_succ, count_const m (fun j hj => h j (by omega)),
      h m (by omega)]
    grind

private theorem block_next (k : Nat) :
    508 + (k + 1) * (k + 1 + 15) = 508 + k * (k + 15) + (16 + 2 * k) := by
  simp only [Nat.add_mul, Nat.mul_add]; omega

private theorem count_block {f b : Nat → Bool} (h : Blocks b f) (k : Nat) :
    ∃ x, blackCountFor f (508 + (k + 1) * (k + 1 + 15)) = blackCountFor f (508 + k * (k + 15)) + x ∧
      if b k then 2 * k + 4 ≤ x ∧ x ≤ 2 * k + 16 else x = 0 := by
  rw [block_next]
  refine ⟨_, (Nat.add_sub_cancel' (blackCountFor_add_bounds f _ _).1).symm, ?_⟩
  cases c : b k
  · have := count_const (f := f) (n := 508 + k * (k + 15)) (c := false) (16 + 2 * k)
      fun j hj => by rw [h k j hj, c]; rfl
    simp [this]
  · have a := count_const (f := f) (n := 508 + k * (k + 15) + 6) (c := true) (4 + 2 * k)
      fun j hj => by
        rw [Nat.add_assoc, h k (6 + j) (by omega), c]
        simp [word, show 6 + j ≤ 9 + 2 * k by omega]
    have b1 := blackCountFor_add_bounds f (508 + k * (k + 15)) 6
    have b2 := blackCountFor_add_bounds f (508 + k * (k + 15) + 6 + (4 + 2 * k)) 6
    have b3 := blackCountFor_add_bounds f (508 + k * (k + 15)) (16 + 2 * k)
    rw [show 508 + k * (k + 15) + 6 + (4 + 2 * k) + 6 = 508 + k * (k + 15) + (16 + 2 * k) by omega]
      at b2
    simp only [ite_true] at a ⊢; omega

/-- At the start of block `k` the excess is `-2 k` times a remainder, up to a multiple of `k`. -/
private theorem excess_block {f : Nat → Bool} {a q : Nat} (h0 : 0 < a) (hq : a ≤ q)
    (h : Blocks (choice a q) f) :
    ∀ k : Nat, ((q : Int) * blackCountFor f (508 + k * (k + 15)) - a * (508 + k * (k + 15) : Nat) +
      2 * k * (k * a % q : Nat)).natAbs ≤ q * (34 * k + 508)
  | 0 => by
    have : blackCountFor f 508 ≤ 508 := by
      have := (blackCountFor_add_bounds f 0 508).2
      rwa [Nat.zero_add, show blackCountFor f 0 = 0 from rfl, Nat.zero_add] at this
    have h1 : q * blackCountFor f 508 ≤ q * 508 := Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
    omega
  | k + 1 => by
    have ih := excess_block h0 hq h k
    obtain ⟨x, hx, hy⟩ := count_block h k
    have r := remainder_succ h0 hq k
    have r1 := Nat.mod_lt ((k + 1) * a) (show 0 < q by omega)
    rw [hx, block_next]
    generalize blackCountFor f (508 + k * (k + 15)) = B at *
    generalize 508 + k * (k + 15) = n at *
    generalize (k + 1) * a % q = M' at *
    generalize k * a % q = M at *
    have e : ∃ y : Nat, y ≤ 16 ∧ (q : Int) * (B + x : Nat) - a * (n + (16 + 2 * k) : Nat) +
        2 * (k + 1 : Nat) * M' = (q * B - a * n + 2 * k * M) + (q * y - 16 * a + 2 * M') := by
      cases c : choice a q k <;> simp only [c, ite_true, ite_false, Bool.false_eq_true] at r hy
      · subst hy
        have : (M' : Int) = M + a := by omega
        exact ⟨0, by omega, by rw [this]; grind⟩
      · obtain ⟨y, rfl⟩ : ∃ y, x = 2 * k + y := ⟨x - 2 * k, by omega⟩
        have : (M' : Int) = M + a - q := by omega
        exact ⟨y, by omega, by rw [this]; grind⟩
    obtain ⟨y, hy1, e⟩ := e
    have hy2 : q * y ≤ q * 16 := Nat.mul_le_mul_left _ hy1
    rw [e, show q * (34 * (k + 1) + 508) = q * (34 * k + 508) + 34 * q by grind]
    omega

private theorem pos_sum : ∀ u, u = (pos u).1 * ((pos u).1 + 15) + (pos u).2
  | 0 => rfl
  | u + 1 => by
    have ih := pos_sum u
    have := block_next (pos u).1
    simp only [pos]; split
    · simp only; omega
    · simp only; omega

private theorem density_blocks {f : Nat → Bool} {a q : Nat} (h0 : 0 < a) (hq : a ≤ q)
    (h : Blocks (choice a q) f) : Density f a q := by
  -- the excess grows at most linearly in the number of blocks, the time quadratically
  have key : ∀ k j, j < 16 + 2 * k → ((q : Int) * blackCountFor f (508 + k * (k + 15) + j) -
      a * (508 + k * (k + 15) + j : Nat)).natAbs ≤ q * (38 * k + 524) := by
    intro k j hj
    have e := excess_block h0 hq h k
    have r1 := Nat.mod_lt (k * a) (show 0 < q by omega)
    have g := blackCountFor_add_bounds f (508 + k * (k + 15)) j
    generalize blackCountFor f (508 + k * (k + 15) + j) = B' at *
    generalize blackCountFor f (508 + k * (k + 15)) = B at *
    generalize 508 + k * (k + 15) = n at *
    generalize k * a % q = M at *
    obtain ⟨y, rfl⟩ : ∃ y, B' = B + y := ⟨B' - B, by omega⟩
    have h1 : q * y ≤ q * (16 + 2 * k) := Nat.mul_le_mul_left _ (by omega)
    have h2 : a * j ≤ q * (16 + 2 * k) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * k * M ≤ 2 * k * q := Nat.mul_le_mul_left _ (by omega)
    have e1 : (q : Int) * (B + y : Nat) - a * (n + j : Nat) =
      (q * B - a * n + 2 * k * M) + (q * y : Nat) - (a * j : Nat) - (2 * k * M : Nat) := by grind
    have e2 : q * (38 * k + 524) = q * (34 * k + 508) + q * (16 + 2 * k) + 2 * k * q := by grind
    rw [e1, e2]; omega
  intro K hK
  refine ⟨508 + K * (q * (38 * (K * (q * 562)) + 524)), fun n hn => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, n = 508 + u := ⟨n - 508, by omega⟩
  have s := pos_sum u
  have l := pos_lt u
  generalize (pos u).1 = k at s l
  generalize (pos u).2 = j at s l
  subst s
  have b := key k j l
  rw [← Nat.add_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left K b) ?_
  by_cases c : k ≤ K * (q * 562)
  · refine Nat.le_trans (Nat.mul_le_mul_left K (Nat.mul_le_mul_left q
      (Nat.add_le_add_right (Nat.mul_le_mul_left 38 c) 524))) ?_
    omega
  · have h1 : q * (38 * k + 524) ≤ q * (562 * k) := Nat.mul_le_mul_left _ (by omega)
    have h2 := Nat.mul_le_mul_right k (show K * (q * 562) ≤ k by omega)
    have h3 := Nat.mul_le_mul_left K h1
    have h4 : K * (q * (562 * k)) = K * (q * 562) * k := by grind
    have h5 : k * (k + 15) = k * k + k * 15 := Nat.mul_add _ _ _
    omega

/-- Endlessly many visits exclude an eventual period: a white cell follows ever longer black runs. -/
private theorem aperiodic_blocks {f b : Nat → Bool} (h : Blocks b f)
    (h1 : ∀ K, ∃ k, K ≤ k ∧ b k = true) : ¬EventuallyPeriodic f := by
  rintro ⟨T, P, hP, hf⟩
  obtain ⟨k, hk, bk⟩ := h1 (T + P)
  have white := h k (10 + 2 * k) (by omega)
  have black := h k (10 + 2 * k - P) (by omega)
  have same := hf (508 + k * (k + 15) + (10 + 2 * k - P)) (by omega)
  rw [show 508 + k * (k + 15) + (10 + 2 * k - P) + P = 508 + k * (k + 15) + (10 + 2 * k) by omega,
    white, black, bk, show word k (10 + 2 * k) = false by simp [word]; omega,
    show word k (10 + 2 * k - P) = true by
      simp [word, show 6 ≤ 10 + 2 * k - P by omega, show 10 + 2 * k - P ≤ 9 + 2 * k by omega]] at same
  cases same

private theorem choice_again {a q : Nat} (h0 : 0 < a) (hq : a ≤ q) (K : Nat) :
    ∃ k, K ≤ k ∧ choice a q k = true := by
  refine Classical.byContradiction fun hn => ?_
  -- without another visit the remainders would grow for ever
  have run : ∀ m, (K + m) * a % q = K * a % q + m * a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have r := remainder_succ h0 hq (K + m)
      have c : choice a q (K + m) = false := by
        cases c : choice a q (K + m) with
        | false => rfl
        | true => exact absurd ⟨_, Nat.le_add_right K m, c⟩ hn
      rw [c, ih] at r
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at r
      rw [← Nat.add_assoc, r, Nat.succ_mul, Nat.add_assoc]
  have r := run q
  have l := Nat.mod_lt ((K + q) * a) (show 0 < q by omega)
  have g := Nat.le_mul_of_pos_right q h0
  omega

/-- One record belongs to a claimed history whose center is white from tick 508 on and, for every
fraction `a / q` with `0 < a ≤ q`, to one whose center is not eventually periodic and has density
`a / q`. -/
theorem one_record_every_density : ∃ R : Nat → Bool → Bool → Int × Int,
    (∃ u, Claimed R u ∧ ∀ t, 508 ≤ t → u t 0 = false) ∧
    ∀ a q : Nat, 0 < a → a ≤ q → ∃ u, Claimed R u ∧
      ¬EventuallyPeriodic (fun t => u t 0) ∧ Density (fun t => u t 0) a q := by
  obtain ⟨R, hR⟩ := one_record
  refine ⟨R, ?_, fun a q h0 hq => ?_⟩
  · obtain ⟨u, hu, hc⟩ := hR fun _ => false
    refine ⟨u, hu, fun t ht => ?_⟩
    have := hc _ _ (pos_lt (t - 508))
    rwa [Nat.add_assoc, ← pos_sum, show 508 + (t - 508) = t by omega, Bool.false_and] at this
  · obtain ⟨u, hu, hc⟩ := hR (choice a q)
    exact ⟨u, hu, aperiodic_blocks hc (choice_again h0 hq), density_blocks h0 hq hc⟩

/-- Two claimed histories with one record. In the first the center is eventually periodic and does
not have density one half, in the second it is not eventually periodic and has density one half. -/
theorem one_record_decides_neither : ∃ R u v, Claimed R u ∧ Claimed R v ∧
    EventuallyPeriodic (fun t => u t 0) ∧ ¬HalfDensity (fun t => u t 0) ∧
    ¬EventuallyPeriodic (fun t => v t 0) ∧ HalfDensity (fun t => v t 0) := by
  obtain ⟨R, ⟨u, hu, hw⟩, hd⟩ := one_record_every_density
  obtain ⟨v, hv, ha, hh⟩ := hd 1 2 (by decide) (by decide)
  refine ⟨R, u, v, hu, hv, ⟨508, 1, by decide, fun t ht => ?_⟩, fun hx => ?_, ha,
    (density_half _).1 hh⟩
  · show u (t + 1) 0 = u t 0
    rw [hw t ht, hw _ (by omega)]
  · obtain ⟨N, hN⟩ := hx 2 (by decide)
    have c := count_const (f := fun t => u t 0) (n := 508) (c := false) (N + 2000)
      fun j _ => hw _ (by omega)
    have := (blackCountFor_add_bounds (fun t => u t 0) 0 508).2
    have z : blackCountFor (fun t => u t 0) 0 = 0 := rfl
    have := hN (508 + (N + 2000)) (by omega)
    simp only [Nat.zero_add, Bool.false_eq_true, ite_false] at *
    omega

end Rule30EventRecord
end Ruliology.CellularAutomata
