module
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30LightCone

/-!
# Rule 30: the connected clusters of black cells

Join two black cells of the space-time picture when they share a side (left, right, up or down,
never a corner). The new cell is `left xor (centre or right)`, so below a black cell the colour is
the opposite of its left neighbour. Exactly one of those two cells is black, and `next` moves to it:
left if black, otherwise down. Every join of two black cells is such a step, taken from one side or
the other (`join_iff_next`). The clusters are therefore the trees of a coalescing walk, the strike:
two black cells are connected exactly when their strikes meet (`linked_iff_meet`).

* `one_outlet`: cut the picture below row `T`, and let every row down to `T` have white cells
  arbitrarily far west. Each cluster of the part above has exactly one black run in row `T`.
* `clusters_ordered`: two clusters do not cross.
* `cluster_convex`: clusters are convex among the black cells ordered by row and column. In each
  column, and in each row, no black cell of another cluster lies between two cells of one cluster.
* `reaches_column`: in a row with a white left half every strike crosses every column to its west.
* `turns_agree_iff`, `turns_realize`: the first `n` turns of a strike and the `n` cells to the left
  of its start determine each other, for every right half. Every infinite sequence of turns has
  exactly one left half.
* `barrier_separates`: a path of white cells that moves at most one column a row is a wall between
  clusters.

`Rule30StrikePeriods` finds the strikes that repeat, and their periods.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Strikes
open Rule30Realization (evol)
open Rule30Jen (rule)

/-- A cell of the space-time picture: the row, then the column. -/
abbrev Cell := Nat × Int

/-- The cell is black in the evolution of the row `x`. -/
def Black (x : Int → Bool) (p : Cell) : Prop := evol x p.1 p.2 = true

/-- The two cells share a side. -/
def Touch (p q : Cell) : Prop :=
  p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1) ∨ p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1)

/-- `q` can be reached from `p` through cells of `S`, each sharing a side with the one before. -/
inductive Linked (S : Cell → Prop) (p : Cell) : Cell → Prop
  | refl : S p → Linked S p p
  | step {q r : Cell} : Linked S p q → Touch q r → S r → Linked S p r

/-- The onward cell: the left neighbour if it is black, otherwise the cell below. -/
def next (x : Int → Bool) (p : Cell) : Cell :=
  if evol x p.1 (p.2 - 1) then (p.1, p.2 - 1) else (p.1 + 1, p.2)

private def iter (f : Cell → Cell) (p : Cell) : Nat → Cell
  | 0 => p
  | n + 1 => f (iter f p n)

/-- The strike from `p`: the cell after `n` onward steps. -/
def strike (x : Int → Bool) (p : Cell) : Nat → Cell
  | 0 => p
  | n + 1 => next x (strike x p n)

variable {x : Int → Bool}

/-! ### One way out -/

/-- Below a black cell the colour is the opposite of its left neighbour. -/
theorem below_black {t : Nat} {z : Int} (h : evol x t z = true) :
    evol x (t + 1) z = !evol x t (z - 1) := by
  show rule _ _ _ = _
  rw [h]; cases evol x t (z - 1) <;> rfl

/-- The onward cell of a black cell is black. -/
theorem next_black {p : Cell} (h : Black x p) : Black x (next x p) := by
  unfold next Black; split
  · assumption
  · next w => show evol x (p.1 + 1) p.2 = true
              rw [below_black h]; simpa using w

private theorem next_touch (p : Cell) : Touch p (next x p) := by
  unfold next Touch; split <;> simp <;> omega

/-- The joins of black cells are the onward steps and nothing else. As every black cell has one
onward cell, and an onward step raises row minus column by one, the black cells form a forest. -/
theorem join_iff_next {p q : Cell} (hp : Black x p) (hq : Black x q) :
    Touch p q ↔ next x p = q ∨ next x q = p := by
  constructor
  · rintro (⟨a, b | b⟩ | ⟨a, b | b⟩)
    · right; unfold Black at hp; unfold next
      rw [← a, show q.2 - 1 = p.2 by omega, ite_eq_left hp]
    · left; unfold Black at hq; unfold next
      rw [a, show p.2 - 1 = q.2 by omega, ite_eq_left hq]
    · left; unfold Black at hq; rw [b, ← a, below_black hp] at hq
      unfold next; rw [ite_eq_right (by simpa using hq), a, ← b]
    · right; unfold Black at hp; rw [b, a, below_black hq] at hp
      unfold next; rw [ite_eq_right (by simpa using hp), ← a, ← b]
  · rintro (h | h)
    · rw [← h]; exact next_touch p
    · have := next_touch (x := x) q
      rw [h] at this; unfold Touch at this ⊢; omega

/-- The first cell of a link is in the set. -/
theorem Linked.head {S : Cell → Prop} {p q : Cell} (h : Linked S p q) : S p := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

/-- The last cell of a link is in the set. -/
theorem Linked.last {S : Cell → Prop} {p q : Cell} (h : Linked S p q) : S q := by
  cases h with
  | refl h => exact h
  | step _ _ h => exact h

private theorem touch_symm {p q : Cell} (h : Touch p q) : Touch q p := by unfold Touch at *; omega

/-- Two links that share a cell make one. -/
theorem Linked.trans {S : Cell → Prop} {p q r : Cell} (h : Linked S p q) (k : Linked S q r) :
    Linked S p r := by
  induction k with
  | refl => exact h
  | step _ t s ih => exact ih.step t s

/-- Links run both ways. -/
theorem Linked.symm {S : Cell → Prop} {p q : Cell} (h : Linked S p q) : Linked S q p := by
  induction h with
  | refl h => exact .refl h
  | step l t s ih => exact ((Linked.refl s).step (touch_symm t) l.last).trans ih

private theorem iter_add (f : Cell → Cell) (p : Cell) (m : Nat) :
    ∀ n, iter f p (m + n) = iter f (iter f p m) n
  | 0 => rfl
  | n + 1 => congrArg f (iter_add f p m n)

private theorem strike_iter (p : Cell) : ∀ n, strike x p n = iter (next x) p n
  | 0 => rfl
  | n + 1 => congrArg (next x) (strike_iter p n)

/-- A strike continued from one of its cells. -/
theorem strike_add (p : Cell) (m n : Nat) : strike x p (m + n) = strike x (strike x p m) n := by
  simp only [strike_iter, iter_add]

/-- A strike from a black cell stays on black. -/
theorem strike_black {p : Cell} (h : Black x p) : ∀ n, Black x (strike x p n)
  | 0 => h
  | n + 1 => next_black (strike_black h n)

/-- If every join in `S` is a step of `f` one way or the other, linked cells run into each other
under `f`. -/
private theorem meet_of_linked {S : Cell → Prop} {f : Cell → Cell}
    (join : ∀ q r, S q → S r → Touch q r → f q = r ∨ f r = q) {p q : Cell} (h : Linked S p q) :
    ∃ m n, iter f p m = iter f q n := by
  induction h with
  | refl => exact ⟨0, 0, rfl⟩
  | @step q r l t s ih =>
    obtain ⟨m, n, e⟩ := ih
    rcases join q r l.last s t with g | g
    · cases n with
      | zero => exact ⟨m + 1, 0, (congrArg f e).trans g⟩
      | succ n =>
        refine ⟨m, n, ?_⟩
        rw [e, Nat.add_comm, iter_add]; exact congrArg (iter f · n) g
    · refine ⟨m, n + 1, ?_⟩
      rw [e, Nat.add_comm n 1, iter_add]; exact congrArg (iter f · n) g.symm

private theorem linked_iter {S : Cell → Prop} {f : Cell → Cell}
    (go : ∀ q, S q → S (f q) ∧ (f q = q ∨ Touch q (f q))) {p : Cell} (h : S p) :
    ∀ n, Linked S p (iter f p n)
  | 0 => .refl h
  | n + 1 => by
    have l := linked_iter go h n
    obtain ⟨s, e | t⟩ := go _ l.last
    · show Linked S p (f _); rw [e]; exact l
    · exact l.step t s

/-- A strike stays in the cluster of its first cell. -/
theorem linked_strike {p : Cell} (h : Black x p) (n : Nat) : Linked (Black x) p (strike x p n) := by
  rw [strike_iter]; exact linked_iter (fun q hq => ⟨next_black hq, .inr (next_touch q)⟩) h n

/-- Two black cells lie in one cluster exactly when their strikes meet. -/
theorem linked_iff_meet {p q : Cell} (hp : Black x p) (hq : Black x q) :
    Linked (Black x) p q ↔ ∃ m n, strike x p m = strike x q n := by
  constructor
  · intro h
    simpa only [strike_iter] using meet_of_linked (fun _ _ a b => (join_iff_next a b).1) h
  · rintro ⟨m, n, e⟩
    have := linked_strike hp m
    rw [e] at this; exact this.trans (linked_strike hq n).symm

/-! ### One outlet for each black run of a row -/

/-- The onward step held at the left end of a black run once row `T` is reached. -/
private def stop (x : Int → Bool) (T : Nat) (p : Cell) : Cell :=
  if evol x p.1 (p.2 - 1) then (p.1, p.2 - 1) else if p.1 < T then (p.1 + 1, p.2) else p

private theorem stop_go {T : Nat} (q : Cell) (h : Black x q ∧ q.1 ≤ T) :
    (Black x (stop x T q) ∧ (stop x T q).1 ≤ T) ∧ (stop x T q = q ∨ Touch q (stop x T q)) := by
  have b := next_black h.1
  have t := next_touch (x := x) q
  unfold next at b t; unfold stop
  split
  · rename_i w; rw [ite_eq_left w] at b t; exact ⟨⟨b, h.2⟩, .inr t⟩
  · rename_i w; rw [ite_eq_right w] at b t
    split
    · exact ⟨⟨b, by simp only; omega⟩, .inr t⟩
    · exact ⟨h, .inl rfl⟩

private theorem stop_join {T : Nat} (q r : Cell) (hq : Black x q ∧ q.1 ≤ T) (hr : Black x r ∧ r.1 ≤ T)
    (t : Touch q r) : stop x T q = r ∨ stop x T r = q := by
  have one : ∀ a b : Cell, b.1 ≤ T → next x a = b → stop x T a = b := by
    intro a b hb e
    unfold next at e; unfold stop
    split
    · rename_i w; rwa [ite_eq_left w] at e
    · rename_i w; rw [ite_eq_right w] at e
      rw [ite_eq_left (by rw [← e] at hb; simp only at hb; omega)]; exact e
  rcases (join_iff_next hq.1 hr.1).1 t with h | h
  · exact .inl (one q r hr.2 h)
  · exact .inr (one r q hq.2 h)

/-- Cut the picture below row `T`, where every row down to `T` has white cells arbitrarily far to
the west, as from any row with a white left half. Each cluster of the part above contains the left
end of exactly one black run of row `T`. So that part has as many clusters as row `T` has black
runs, and two runs are never joined through the rows above. -/
theorem one_outlet {T : Nat} (white : ∀ t, t ≤ T → ∀ z, ∃ y, y ≤ z ∧ evol x t y = false) {p : Cell}
    (hp : Black x p) (hT : p.1 ≤ T) :
    ∃ y, (evol x T y = true ∧ evol x T (y - 1) = false) ∧
      Linked (fun q => Black x q ∧ q.1 ≤ T) p (T, y) ∧
      ∀ z, evol x T z = true ∧ evol x T (z - 1) = false →
        Linked (fun q => Black x q ∧ q.1 ≤ T) p (T, z) → z = y := by
  have fixed : ∀ y, evol x T (y - 1) = false → ∀ n, iter (stop x T) (T, y) n = (T, y) := by
    intro y hy n
    induction n with
    | zero => rfl
    | succ n ih =>
      show stop x T _ = _
      rw [ih]; simp [stop, hy]
  -- from a black cell the held walk reaches the left end of its run
  have left : ∀ (k : Nat) (t : Nat) (z : Int), t ≤ T → evol x t (z - k) = false → evol x t z = true →
      ∃ n y, iter (stop x T) (t, z) n = (t, y) ∧ evol x t y = true ∧ evol x t (y - 1) = false := by
    intro k
    induction k with
    | zero => intro t z _ a b; simp [b] at a
    | succ k ih =>
      intro t z ht a b
      cases w : evol x t (z - 1) with
      | false => exact ⟨0, z, rfl, b, w⟩
      | true =>
        obtain ⟨n, y, e, h⟩ := ih t (z - 1) ht
          (by rw [show z - 1 - (k : Int) = z - (k + 1 : Nat) by omega]; exact a) w
        refine ⟨1 + n, y, ?_, h⟩
        rw [iter_add]
        show iter _ (stop x T (t, z)) n = _
        rw [show stop x T (t, z) = (t, z - 1) by simp [stop, w]]; exact e
  have down : ∀ (d : Nat) (q : Cell), q.1 + d = T → Black x q →
      ∃ n y, iter (stop x T) q n = (T, y) ∧ evol x T y = true ∧ evol x T (y - 1) = false := by
    intro d
    induction d with
    | zero =>
      rintro ⟨t, z⟩ ht hq
      obtain rfl : t = T := by simpa using ht
      obtain ⟨y, hy, w⟩ := white t (Nat.le_refl _) z
      exact left (z - y).toNat t z (Nat.le_refl _)
        (by rw [show z - ((z - y).toNat : Int) = y by omega]; exact w) hq
    | succ d ih =>
      rintro ⟨t, z⟩ ht hq
      simp only at ht
      obtain ⟨v, hv, w⟩ := white t (by omega) z
      obtain ⟨n, y, e, b, g⟩ :=
        left (z - v).toNat t z (by omega)
          (by rw [show z - ((z - v).toNat : Int) = v by omega]; exact w) hq
      obtain ⟨m, u, f, h⟩ := ih (t + 1, y) (by simp only; omega)
        (by show evol x (t + 1) y = true; rw [below_black b, g]; rfl)
      refine ⟨n + (1 + m), u, ?_, h⟩
      rw [iter_add, e, iter_add]
      show iter _ (stop x T (t, y)) m = _
      rw [show stop x T (t, y) = (t + 1, y) by simp [stop, g, show t < T by omega]]; exact f
  obtain ⟨n, y, e, h⟩ := down (T - p.1) p (by omega) hp
  have l := linked_iter (S := fun q => Black x q ∧ q.1 ≤ T) (fun q hq => stop_go q hq) ⟨hp, hT⟩ n
  rw [e] at l
  refine ⟨y, h, l, fun z hz k => ?_⟩
  obtain ⟨m, r, c⟩ := meet_of_linked (fun a b ha hb => stop_join a b ha hb) (l.symm.trans k)
  rw [fixed y h.2, fixed z hz.2] at c
  exact (congrArg Prod.snd c).symm

/-! ### Convexity -/

/-- Each step raises row minus column by one. -/
theorem strike_level (p : Cell) : ∀ n, ((strike x p n).1 : Int) - (strike x p n).2 = p.1 - p.2 + n
  | 0 => by simp [strike]
  | n + 1 => by
    have := strike_level p n
    show ((next x (strike x p n)).1 : Int) - (next x (strike x p n)).2 = _
    unfold next; split <;> simp only <;> omega

/-- Each step goes down at most one row and never up. -/
theorem strike_row (p : Cell) : ∀ n, p.1 ≤ (strike x p n).1 ∧ (strike x p n).1 ≤ p.1 + n
  | 0 => by simp [strike]
  | n + 1 => by
    have := strike_row p n
    show p.1 ≤ (next x (strike x p n)).1 ∧ (next x (strike x p n)).1 ≤ _
    unfold next; split <;> simp only <;> omega

/-- Strikes on one antidiagonal keep their order. -/
theorem strike_order {p q : Cell} (l : (p.1 : Int) - p.2 = q.1 - q.2) (h : p.1 ≤ q.1) :
    ∀ n, (strike x p n).1 ≤ (strike x q n).1
  | 0 => h
  | n + 1 => by
    have ih := strike_order l h n
    have a := strike_level (x := x) p n
    have b := strike_level (x := x) q n
    have := strike_row (x := x) (strike x p n) 1
    have := strike_row (x := x) (strike x q n) 1
    by_cases e : (strike x p n).1 = (strike x q n).1
    · have : strike x p n = strike x q n := Prod.ext e (by omega)
      show (next x _).1 ≤ (next x _).1
      rw [this]; exact Nat.le_refl _
    · simp only [strike] at *; omega

/-- Clusters do not cross. If the cell `p` of one cluster lies weakly above and to the left of the cell
`q` of another, no cell of the second cluster lies weakly above and to the left of a cell of the first:
otherwise the two are one cluster. -/
theorem clusters_ordered {p q p' q' : Cell} (h : Linked (Black x) p p')
    (k : Linked (Black x) q q') (r₁ : p.1 ≤ q.1) (c₁ : p.2 ≤ q.2) (r₂ : q'.1 ≤ p'.1)
    (c₂ : q'.2 ≤ p'.2) : Linked (Black x) p q := by
  -- in the order of rows, the strike of the cell above and to the left is never below
  have squeeze : ∀ {a b : Cell}, a.1 ≤ b.1 → a.2 ≤ b.2 → ∀ i j : Nat,
      (a.1 : Int) - a.2 + i = b.1 - b.2 + j → (strike x a i).1 ≤ (strike x b j).1 := by
    intro a b hr hc i j hl
    by_cases s : (a.1 : Int) - a.2 ≤ b.1 - b.2
    · obtain ⟨d, rfl⟩ : ∃ d, i = d + j := ⟨i - j, by omega⟩
      rw [strike_add]
      have := strike_level (x := x) a d
      have := strike_row (x := x) a d
      exact strike_order (by omega) (by omega) j
    · obtain ⟨d, rfl⟩ : ∃ d, j = d + i := ⟨j - i, by omega⟩
      rw [strike_add]
      have := strike_level (x := x) b d
      have := strike_row (x := x) b d
      exact strike_order (by omega) (by omega) i
  obtain ⟨i, j, e⟩ := (linked_iff_meet h.head h.last).1 h
  obtain ⟨m, n, f⟩ := (linked_iff_meet k.head k.last).1 k
  have li := strike_level (x := x) p i
  have lj := strike_level (x := x) p' j
  have lm := strike_level (x := x) q m
  have ln := strike_level (x := x) q' n
  rw [e] at li
  rw [f] at lm
  -- run all four strikes on to one antidiagonal past both meetings
  obtain ⟨a, b, hab⟩ : ∃ a b : Nat, (p.1 : Int) - p.2 + (i + a : Nat) = q.1 - q.2 + (m + b : Nat) :=
    ⟨((q.1 : Int) - q.2 + m - (p.1 - p.2 + i)).toNat, ((p.1 : Int) - p.2 + i - (q.1 - q.2 + m)).toNat,
      by omega⟩
  have e' : strike x p (i + a) = strike x p' (j + a) := by rw [strike_add, strike_add, e]
  have f' : strike x q (m + b) = strike x q' (n + b) := by rw [strike_add, strike_add, f]
  have s₁ := squeeze r₁ c₁ (i + a) (m + b) hab
  have s₂ := squeeze r₂ c₂ (n + b) (j + a) (by omega)
  rw [← e', ← f'] at s₂
  have u := strike_level (x := x) p (i + a)
  have v := strike_level (x := x) q (m + b)
  exact (linked_iff_meet h.head k.head).2 ⟨i + a, m + b, Prod.ext (by omega) (by omega)⟩

/-- Clusters are convex: if `p` and `q` are in one cluster and the black cell `m` lies weakly below
and to the right of `p`, and weakly above and to the left of `q`, then `m` is in it too. With `p.2 =
q.2` this says that the black cells which a cluster has in a column are consecutive black cells of
that column; with `p.1 = q.1`, the same for a row. -/
theorem cluster_convex {p m q : Cell} (h : Linked (Black x) p q) (hm : Black x m)
    (r₁ : p.1 ≤ m.1) (c₁ : p.2 ≤ m.2) (r₂ : m.1 ≤ q.1) (c₂ : m.2 ≤ q.2) : Linked (Black x) p m :=
  clusters_ordered h (.refl hm) r₁ c₁ r₂ c₂

/-! ### Every strike goes west -/

section LeftWhite
variable {lo : Int} (hleft : ∀ p, p < lo → x p = false)
include hleft

/-- From a row with a white left half, every strike crosses every column to its west. With
`cluster_convex` the black cells of a column split into blocks of consecutive ones, one block for
each cluster with a cell at or east of it. -/
theorem reaches_column {p : Cell} (hp : Black x p) {c : Int} (hc : c ≤ p.2) :
    ∃ n, (strike x p n).2 = c := by
  -- a strike held in one column for ever would alternate black and white columns all the way west
  have leaves : ∀ q : Cell, Black x q → ∃ n, (strike x q n).2 = q.2 - 1 := by
    intro q hq
    apply Classical.byContradiction; intro no
    have stay : ∀ n, strike x q n = (q.1 + n, q.2) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have g : ¬evol x (q.1 + n) (q.2 - 1) = true := fun g => no ⟨n + 1, by
          show (next x _).2 = _
          rw [ih]; simp [next, g]⟩
        show next x _ = _
        rw [ih]; simp [next, g]; omega
    have col : ∀ n, evol x (q.1 + n) q.2 = true := fun n => by
      have := strike_black hq n; rwa [stay] at this
    have alt : ∀ j : Nat, (∀ n, evol x (q.1 + n) (q.2 - 2 * j) = true) := by
      intro j
      induction j with
      | zero => simpa using col
      | succ j ih =>
        have w : ∀ n, evol x (q.1 + n) (q.2 - 2 * j - 1) = false := fun n => by
          have := below_black (ih n)
          rw [show q.1 + n + 1 = q.1 + (n + 1) by omega, ih] at this
          simpa using this.symm
        intro n
        have := Rule30FiniteConfigs.evol_left x (q.1 + n) (q.2 - 2 * j - 1)
        rw [show q.1 + n + 1 = q.1 + (n + 1) by omega, w, w,
          show q.2 - 2 * (j : Int) - 1 + 1 = q.2 - 2 * j by omega, ih] at this
        rw [show q.2 - 2 * ((j + 1 : Nat) : Int) = q.2 - 2 * j - 1 - 1 by omega, this]; rfl
    have := alt (q.2 - lo + q.1 + 1).toNat 0
    rw [Nat.add_zero, Rule30FiniteConfigs.evol_eq_false_of_lt hleft _ _ (by omega)] at this
    contradiction
  have go : ∀ k : Nat, ∃ n, (strike x p n).2 = p.2 - k := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [strike]⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := leaves _ (strike_black hp n)
      exact ⟨n + m, by rw [strike_add, hm, hn]; omega⟩
  obtain ⟨n, hn⟩ := go (p.2 - c).toNat
  exact ⟨n, by omega⟩

end LeftWhite

/-! ### The turns are the cells to the left -/

/-- The `n`-th turn of the strike from column `a` of row 0: `true` for a step left, `false` for a
step down. -/
def turn (x : Int → Bool) (a : Int) (n : Nat) : Bool :=
  evol x (strike x (0, a) n).1 ((strike x (0, a) n).2 - 1)

private theorem agree {x y : Int → Bool} {t : Nat} {z : Int} (h : ∀ i, z - t ≤ i → x i = y i) :
    evol x t z = evol y t z :=
  Rule30LightCone.evol_window fun q hq _ => h q hq

/-- Rows that agree from `a - n` on have the same strike for `n` steps. -/
private theorem same_strike {x y : Int → Bool} {a : Int} :
    ∀ n : Nat, (∀ i, a - n ≤ i → x i = y i) → strike x (0, a) n = strike y (0, a) n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := same_strike (x := x) (y := y) (a := a) n fun i hi => h i (by omega)
    have l := strike_level (x := x) (0, a) n
    show next x _ = next y _
    rw [ih] at l ⊢
    generalize strike y (0, a) n = q at l
    simp only at l
    have e : evol x q.1 (q.2 - 1) = evol y q.1 (q.2 - 1) := agree fun i hi => h i (by omega)
    unfold next; rw [e]

private theorem turn_iff {x y : Int → Bool} {a : Int} {n : Nat} (h : ∀ i, a - n ≤ i → x i = y i) :
    turn x a n = turn y a n ↔ x (a - n - 1) = y (a - n - 1) := by
  have l := strike_level (x := x) (0, a) n
  unfold turn
  rw [← same_strike n h]
  generalize strike x (0, a) n = q at l
  simp only at l
  rw [show a - n - 1 = q.2 - 1 - q.1 by omega]
  constructor
  · intro e
    apply Classical.byContradiction; intro ne
    have := Rule30LightCone.evol_flip_leftmost (x := x) (x' := y) q.1 (q.2 - 1)
      (fun i hi _ => (h i (by omega)).symm) (by revert ne; cases x _ <;> cases y _ <;> simp)
    rw [e] at this; revert this; cases evol y q.1 (q.2 - 1) <;> simp
  · intro e
    refine agree fun i hi => ?_
    by_cases s : i = q.2 - 1 - q.1
    · rw [s]; exact e
    · exact h i (by omega)

/-- Fix the cells from `a` on, with any colours. The first `n` turns of the strike from `a` and the
`n` cells to the left of `a` determine each other. So over independent fair bits on the left the
turns are independent fair bits. -/
theorem turns_agree_iff {x y : Int → Bool} {a : Int} (h : ∀ i, a ≤ i → x i = y i) :
    ∀ n : Nat, (∀ m, m < n → turn x a m = turn y a m) ↔ ∀ i, a - n ≤ i → i < a → x i = y i
  | 0 => ⟨fun _ i _ _ => by omega, fun _ m _ => by omega⟩
  | n + 1 => by
    have ih := turns_agree_iff h n
    have all : (∀ i, a - n ≤ i → i < a → x i = y i) → ∀ i, a - n ≤ i → x i = y i := fun k i hi => by
      by_cases s : a ≤ i
      · exact h i s
      · exact k i hi (by omega)
    constructor
    · intro t i lo hi
      have k := all (ih.1 fun m hm => t m (by omega))
      by_cases s : i = a - n - 1
      · rw [s]; exact (turn_iff k).1 (t n (by omega))
      · exact k i (by omega)
    · intro c m hm
      have k : ∀ i, a - n ≤ i → i < a → x i = y i := fun i lo hi => c i (by omega) hi
      by_cases s : m = n
      · rw [s]; exact (turn_iff (all k)).2 (c _ (by omega) (by omega))
      · exact ih.2 k m (by omega)

/-- The row built cell by cell to the left of `a` so that the turns are `w`. -/
private def build (r : Int → Bool) (a : Int) (w : Nat → Bool) : Nat → Int → Bool
  | 0 => r
  | n + 1 => fun i => if i = a - n - 1 then xor (build r a w n i) (xor (turn (build r a w n) a n) (w n))
      else build r a w n i

/-- For every row `r` and every sequence `w` of turns exactly one row agrees with `r` from `a` on
and has the turns `w` for ever. -/
theorem turns_realize (r : Int → Bool) (a : Int) (w : Nat → Bool) :
    ∃ x : Int → Bool, (∀ i, a ≤ i → x i = r i) ∧ (∀ n, turn x a n = w n) ∧
      ∀ y : Int → Bool, (∀ i, a ≤ i → y i = r i) → (∀ n, turn y a n = w n) → y = x := by
  have keep : ∀ (d n : Nat) i, a - n ≤ i → build r a w (n + d) i = build r a w n i := by
    intro d n i hi
    induction d with
    | zero => rfl
    | succ d ih => rw [← ih]; exact ite_eq_right (show ¬i = a - (n + d : Nat) - 1 by omega)
  let x : Int → Bool := fun i => build r a w (a - i).toNat i
  have near : ∀ (n : Nat) i, a - n ≤ i → x i = build r a w n i := by
    intro n i hi
    show build r a w (a - i).toNat i = _
    rw [← keep (n - (a - i).toNat) (a - i).toNat i (by omega),
      show (a - i).toNat + (n - (a - i).toNat) = n by omega]
  have right : ∀ i, a ≤ i → x i = r i := fun i hi => near 0 i (by simpa using hi)
  have good : ∀ n, turn x a n = w n := by
    intro n
    have here : x (a - n - 1) =
        xor (build r a w n (a - n - 1)) (xor (turn (build r a w n) a n) (w n)) := by
      rw [near (n + 1) _ (by omega)]; show (if _ then _ else _) = _; rw [ite_eq_left rfl]
    have t := turn_iff (x := x) (y := build r a w n) (n := n) fun i hi => near n i hi
    rw [here] at t
    revert t
    cases turn x a n <;> cases turn (build r a w n) a n <;> cases w n <;>
      cases build r a w n (a - n - 1) <;> simp
  refine ⟨x, right, good, fun y hr hw => funext fun i => ?_⟩
  by_cases s : a ≤ i
  · rw [hr i s, right i s]
  · exact (turns_agree_iff (fun i hi => (hr i hi).trans (right i hi).symm) (a - i).toNat).1
      (fun m _ => (hw m).trans (good m).symm) i (by omega) (by omega)

/-! ### White barriers -/

/-- A strike cannot step over a path of white cells that moves at most one column a row: from row
`T` on it stays on its side. -/
theorem strike_side {W : Nat → Int} {T : Nat} (white : ∀ t, T ≤ t → evol x t (W t) = false)
    (slow : ∀ t, T ≤ t → W t - 1 ≤ W (t + 1) ∧ W (t + 1) ≤ W t + 1) {p : Cell} (hp : Black x p)
    (hT : T ≤ p.1) (n : Nat) : p.2 < W p.1 ↔ (strike x p n).2 < W (strike x p n).1 := by
  have off : ∀ m, (strike x p m).2 ≠ W (strike x p m).1 := fun m e => by
    have b := strike_black hp m
    unfold Black at b
    rw [e, white _ (Nat.le_trans hT (strike_row p m).1)] at b
    contradiction
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    refine ih.trans ?_
    have a := off n
    have b := off (n + 1)
    have s := slow _ (Nat.le_trans hT (strike_row (x := x) p n).1)
    show (strike x p n).2 < W (strike x p n).1 ↔ (next x (strike x p n)).2 < W (next x (strike x p n)).1
    change (next x (strike x p n)).2 ≠ W (next x (strike x p n)).1 at b
    unfold next at b ⊢
    split at b <;> split <;> simp only at * <;> first | omega | contradiction

/-- A path of white cells that moves at most one column a row, from row `T` on, is a wall: black
cells of later rows on its two sides are never in one cluster. A left diagonal that has turned
white for good is such a path. -/
theorem barrier_separates {W : Nat → Int} {T : Nat} (white : ∀ t, T ≤ t → evol x t (W t) = false)
    (slow : ∀ t, T ≤ t → W t - 1 ≤ W (t + 1) ∧ W (t + 1) ≤ W t + 1) {p q : Cell} (hp : T ≤ p.1)
    (hq : T ≤ q.1) (west : p.2 < W p.1) (east : W q.1 ≤ q.2) : ¬Linked (Black x) p q := by
  intro h
  obtain ⟨m, n, e⟩ := (linked_iff_meet h.head h.last).1 h
  have a := (strike_side white slow h.head hp m).1 west
  rw [e] at a
  have := (strike_side white slow h.last hq n).2 a
  omega

end Ruliology.CellularAutomata.Rule30Strikes
