module

public import Ruliology.CellularAutomata.Rule30AutomaticBridge
public import Ruliology.CellularAutomata.Rule30LaneSearch
public import Ruliology.CellularAutomata.Rule30WhiteDiagonalSearch

/-!
# Repeating pairs of columns beside a black diagonal

Let a diagonal that moves west one cell a tick be black from some tick on, for example the western edge
of a finite row in a white sea, or the last cell of a row that grows west by one cell a tick. Columns
are counted from a wall at place `0` to the west. The wall may do anything.

* `never_constant`: no column from the second on is ever constant from some tick on.
* `no_pair_of_two`: if the next diagonal outside has the period one or two from some tick on, two
  neighbouring columns never repeat together, whatever the period. For a white outside this is Jen's
  theorem for neighbours.
* `pair_below_36`: if two neighbouring columns repeat together after `p < 36` ticks, then `p = 14` or
  `p = 28`, and from the onset all columns at or west of the pair, except the wall and its first
  neighbour, show one pattern, which reads the word `Q` of 28 letters from east to west and moves six
  letters a tick.
* `beside_wall`: if the wall has one colour from some tick on, no other column has, and two neighbouring
  columns, at any distance from the wall, repeat together after 36 ticks at the earliest. Only the cells
  between the wall and the black diagonal have to obey the rule.
* `wall_36`: beside a wall of either colour there is such a row in which every column repeats after 36
  ticks. Away from the wall it is the tile `Rule30WhiteDiagonalSearch.tile36`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BlackDiagonal

open Rule30AutomaticBridge (eq_of_mod_eq)
open Rule30Jen (periodic_mul)
open Rule30LaneSearch (lane lane_congr lane_of_two closing)
open Rule30WhiteDiagonalSearch (tile36 tile36_rule)

/-- `s t j` is the cell `j` places west of a wall at the tick `t`. All cells west of the wall obey the
rule. -/
def West (s : Nat → Nat → Bool) : Prop := ∀ t j, s (t+1) (j+1) = xor (s t (j+2)) (s t (j+1) || s t j)

/-- From the tick `S` on the columns `b` and `b+1` repeat after `p` ticks. -/
def Pair (s : Nat → Nat → Bool) (b S p : Nat) : Prop :=
  ∀ t, S ≤ t → s (t+p) b = s t b ∧ s (t+p) (b+1) = s t (b+1)

/-- The word `1001111110000011000101101100` again and again, read from east to west. -/
def Q (i : Int) : Bool := Nat.testBit 57197049 (i%28).toNat

/-- The letter depends on the place modulo 28 only. -/
theorem Q_congr {i j : Int} (h : i%28 = j%28) : Q i = Q j := by rw [Q, Q, h]

/-- In the next row the word stands six letters on. -/
theorem Q_rule (i : Int) : Q (i+7) = xor (Q (i+2)) (Q (i+1) || Q i) := by
  have key : ∀ n : Nat, n < 28 → Q (n+7) = xor (Q (n+2)) (Q (n+1) || Q n) := by decide +kernel
  obtain ⟨n, hn, e⟩ : ∃ n : Nat, n < 28 ∧ i%28 = n%28 := ⟨(i%28).toNat, by omega, by omega⟩
  rw [Q_congr (i := i+7) (j := n+7) (by omega), Q_congr (i := i+2) (j := n+2) (by omega),
    Q_congr (i := i+1) (j := n+1) (by omega), Q_congr (i := i) (j := n) e, key n hn]

variable {s : Nat → Nat → Bool} {a b p S T W n : Nat}

private theorem outer (h : West s) (t j : Nat) :
    s t (j+2) = xor (s (t+1) (j+1)) (s t (j+1) || s t j) := by
  rw [h t j, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-! ### The diagonals outside the black one -/

private theorem lanes (h : West s) (o : ∀ t, s (T+t) (a+t) = true) : ∀ k t,
    s (T+t) (a+t+k) = lane (fun i => s (T+i) (a+i+1)) k t
  | 0, t => o t
  | 1, t => rfl
  | k+2, t => by
    rw [← Nat.add_assoc, outer h, lane, ← lanes h o k t, ← lanes h o (k+1) t, ← lanes h o k (t+1),
      Bool.or_comm, show a+(t+1)+k = a+t+k+1 by omega]
    rfl

/-- If two neighbouring columns repeat, all columns farther west do. -/
theorem pair_west (h : West s) (e : Pair s b S p) : ∀ j t, S ≤ t → s (t+p) (b+j) = s t (b+j)
  | 0, t, ht => (e t ht).1
  | 1, t, ht => (e t ht).2
  | j+2, t, ht => by
    have x := pair_west h e (j+1) (t+1) (by omega)
    rw [Nat.add_right_comm] at x
    rw [← Nat.add_assoc, outer h, outer h t, Nat.add_assoc b j 1, x, pair_west h e (j+1) t ht,
      pair_west h e j t ht]

/-- The lanes close after every multiple of the period. -/
private theorem closes (h : West s) (o : ∀ t, s (T+t) (a+t) = true) (e : Pair s b S p) (k i : Nat) :
    lane (fun i => s (T+(S+b)+i) (a+(S+b)+i+1)) (k*p) i = true ∧
    lane (fun i => s (T+(S+b)+i) (a+(S+b)+i+1)) (k*p+1) i =
      s (T+(S+b)+(i+k*p)) (a+(S+b)+(i+k*p)+1) := by
  have o' (t : Nat) : s (T+(S+b)+t) (a+(S+b)+t) = true := by
    rw [Nat.add_assoc, Nat.add_assoc a]; exact o _
  have back (j : Nat) : s (T+(S+b)+i+k*p) (a+(S+b)+i+j) = s (T+(S+b)+i) (a+(S+b)+i+j) := by
    have := periodic_mul (f := fun t => s t (b+(a+S+i+j))) (pair_west h e _) k (T+(S+b)+i) (by omega)
    rwa [show b+(a+S+i+j) = a+(S+b)+i+j by omega] at this
  rw [← lanes h o', ← lanes h o', ← back, ← back]
  constructor
  · rw [Nat.add_assoc, Nat.add_assoc (a+(S+b))]; exact o' _
  · rw [Nat.add_assoc, ← Nat.add_assoc (a+(S+b)+i), Nat.add_assoc (a+(S+b))]

private theorem no_constant_pair (h : West s) (o : ∀ t, s (T+t) (a+t) = true) (e : Pair s b S 1) :
    False := by
  have x := (closes h o e 1 0).1
  have y := (closes h o e 2 0).1
  rw [show 2*1 = 0+2 from rfl, lane] at y
  simp [lane] at y

/-- Beside a black diagonal no column from the second on is ever constant from some tick on. On the
whole line this is every column, since the wall may stand anywhere east of it. -/
theorem never_constant (h : West s) (o : ∀ t, s (T+t) (a+t) = true) (b S : Nat) (c : Bool) :
    ∃ t, S ≤ t ∧ s t (b+2) ≠ c := by
  refine Classical.byContradiction fun n => ?_
  have all (t : Nat) (ht : S ≤ t) : s t (b+2) = c := Decidable.byContradiction fun e => n ⟨t, ht, e⟩
  cases c with
  | true =>
    have west (t : Nat) (ht : S ≤ t) : s t (b+2+1) = false := by
      have := h t (b+1)
      rw [all _ (by omega), all t ht] at this
      simpa using this
    exact no_constant_pair h o (b := b+2) (S := S) fun t ht =>
      ⟨by rw [all _ (by omega), all t ht], by rw [west _ (by omega), west t ht]⟩
  | false =>
    obtain ⟨U, c, k⟩ := Rule30Prize.eventually_const_of_mono (f := fun t => s t (b+1)) (T := S)
      fun t ht e => by
      have := h t b
      rw [all t ht, show s t (b+1) = true from e] at this
      simpa using this
    exact no_constant_pair h o (b := b+1) (S := S+U) fun t ht =>
      ⟨by rw [k _ (by omega), k t (by omega)], by rw [all _ (by omega), all t (by omega)]⟩

/-- If the diagonal outside the black one has the period one or two from some tick on, two neighbouring
columns never repeat together, whatever the period. -/
theorem no_pair_of_two (h : West s) (o : ∀ t, s (T+t) (a+t) = true)
    (two : ∀ t, W ≤ t → s (T+t+2) (a+t+3) = s (T+t) (a+t+1)) (b S p : Nat) (hp : 0 < p) :
    ¬ Pair s b S p := by
  intro e
  have l := lane_of_two (d := fun i => s (T+(S+b)+i) (a+(S+b)+i+1)) (T := W) (fun t ht => by
    have := two (S+b+t) (by omega)
    rwa [show T+(S+b+t)+2 = T+(S+b)+(t+2) by omega, show a+(S+b+t)+3 = a+(S+b)+(t+2)+1 by omega,
      show T+(S+b+t) = T+(S+b)+t by omega, show a+(S+b+t)+1 = a+(S+b)+t+1 by omega] at this)
    (5*p-5) W (Nat.le_refl _)
  rw [show 5*p-5+5 = 5*p by omega, (closes h o e 5 W).1] at l
  cases l

/-! ### One letter at a time to the east -/

/-- Two columns with the word stand west of the columns `x` and `y`, whose cells at the tick `n` are
given. In each continuation something goes wrong within `f` ticks, or else `x` has its letter of the
word at the tick `m`. -/
private def held (q m : Nat) : Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _ => false
  | f+1, n, x, y => (n == m && x == Q (q+6*n)) || Q (q+6*n+7) != xor (Q (q+6*n+2)) (Q (q+6*n+1) || x) ||
      [false, true].all fun z => held q m f (n+1) (xor (Q (q+6*n+1)) (x || y)) (xor x (y || z))

private theorem held_ok {q m : Nat} {x y z : Nat → Bool}
    (e : ∀ n : Nat, Q (q+6*n+7) = xor (Q (q+6*n+2)) (Q (q+6*n+1) || x n))
    (ex : ∀ n : Nat, x (n+1) = xor (Q (q+6*n+1)) (x n || y n))
    (ey : ∀ n, y (n+1) = xor (x n) (y n || z n)) :
    ∀ f n, held q m f n (x n) (y n) = true → x m = Q (q+6*m)
  | f+1, n, h => by
    simp only [held, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at h
    rcases h with (⟨r, h⟩ | h) | h
    · rw [← r, h]
    · exact absurd (e n) h
    · have := h (z n) (by cases z n <;> simp)
      rw [← ex, ← ey] at this
      exact held_ok e ex ey f (n+1) this

/-- How long the next column may differ, if two columns have the word from a tick on at which it should
read the letter `q`. -/
def wait (q : Int) : Nat := if q%28 = 23 then 1 else if q%28 = 0 ∨ 23 < q%28 then 0 else 2

private theorem wait_le (q : Int) : wait q ≤ 2 := by unfold wait; split <;> (try split) <;> omega

/-- If two neighbouring columns read the word from the tick `u` on, the next column to the east does so
too, after a wait of at most two ticks. -/
theorem next_column (h : West s) {z : Int} {j u : Nat}
    (one : ∀ t : Nat, u ≤ t → s t (j+3) = Q (z+(j+3)+6*t))
    (two : ∀ t : Nat, u ≤ t → s t (j+4) = Q (z+(j+4)+6*t)) {t : Nat} (ht : u+wait (z+(j+2)+6*u) ≤ t) :
    s t (j+2) = Q (z+(j+2)+6*t) := by
  have check : ∀ q : Nat, q < 28 → ∀ m, m < 3 → wait q ≤ m → ∀ x y, held q m 7 0 x y = true := by
    decide +kernel
  have go (v m : Nat) (hv : u ≤ v) (hm : m < 3) (w : wait (z+(j+2)+6*v) ≤ m) :
      s (v+m) (j+2) = Q (z+(j+2)+6*(v+m:Nat)) := by
    obtain ⟨q, lq, eq⟩ : ∃ q : Nat, q < 28 ∧ (q:Int)%28 = (z+(j+2)+6*v)%28 :=
      ⟨((z+(j+2)+6*v)%28).toNat, by omega, by omega⟩
    have c (n : Nat) : s (v+n) (j+3) = Q (q+6*n+1) := by rw [one _ (by omega)]; exact Q_congr (by omega)
    have c' (n : Nat) : s (v+n) (j+4) = Q (q+6*n+2) := by
      rw [two _ (by omega)]; exact Q_congr (by omega)
    have := held_ok (q := q) (m := m) (x := fun n => s (v+n) (j+2)) (y := fun n => s (v+n) (j+1))
      (z := fun n => s (v+n) j)
      (fun n => by rw [← c, ← c', ← h (v+n) (j+2)]; exact (Q_congr (by omega)).trans (c (n+1)).symm)
      (fun n => by rw [← c]; exact h (v+n) (j+1)) (fun n => h (v+n) j) 7 0
      (check q lq m hm (by rw [wait] at w ⊢; rwa [eq]) _ _)
    exact this.trans (Q_congr (by omega))
  by_cases c : t < u+3
  · have := go u (t-u) (Nat.le_refl _) (by omega) (by omega)
    rwa [show u+(t-u) = t by omega] at this
  · have := go (t-2) 2 (by omega) (by omega) (wait_le _)
    rwa [show t-2+2 = t by omega] at this

/-! ### Periods below 36 -/

private theorem lane_word (r : Nat) :
    ∀ k i : Nat, lane (fun t => decide ((t+r)%4 ≠ 0)) k i = Q (7*(i+r)+k)
  | 0, i => by
    have key : ∀ m : Nat, m < 4 → Q (7*m) = true := by decide +kernel
    rw [lane, ← key ((i+r)%4) (by omega)]; exact Q_congr (by omega)
  | 1, i => by
    have key : ∀ m : Nat, m < 4 → decide (m ≠ 0) = Q (7*m+1) := by decide +kernel
    rw [lane, key _ (by omega)]; exact Q_congr (by omega)
  | k+2, i => by
    rw [lane, lane_word r k, lane_word r k, lane_word r (k+1),
      show (7*((i+1:Nat)+r)+k : Int) = 7*(i+r)+k+7 by omega, Q_rule,
      Bool.or_comm (Q _), Bool.xor_assoc, show (7*(i+r)+(k+1:Nat) : Int) = 7*(i+r)+k+1 by omega,
      Bool.xor_self, Bool.xor_false]
    exact Q_congr (by omega)

/-- If two neighbouring columns beside a black diagonal repeat together after `p < 36` ticks, then
`p = 14` or `p = 28`. From the tick on at which the repetition starts, they and all columns farther west
read the word `Q`, which moves six letters a tick. Only the wall and its neighbour are left out. -/
theorem pair_below_36 (h : West s) (o : ∀ t, s (T+t) (a+t) = true) (hp : 0 < p) (lt : p < 36)
    (e : Pair s b S p) :
    (p = 14 ∨ p = 28) ∧
      ∃ z : Int, ∀ t : Nat, S ≤ t → ∀ j : Nat, b ≤ j → 2 ≤ j → s t j = Q (z+j+6*t) := by
  obtain ⟨c, r, hr⟩ := closing hp lt (closes h o e)
  refine ⟨c, 7*r-6*T-7*(S+b:Nat)-a, ?_⟩
  have per (j : Nat) (hj : b ≤ j) (t : Nat) (ht : S ≤ t) : s (t+28) j = s t j := by
    have := pair_west h e (j-b)
    rw [show b+(j-b) = j by omega] at this
    rcases c with rfl | rfl
    · rw [show t+28 = t+14+14 by omega, this _ (by omega), this t ht]
    · exact this t ht
  have far (t : Nat) (ht : S ≤ t) (j : Nat) (hj : a+(S+b)+150 ≤ j) :
      s t j = Q (7*r-6*T-7*(S+b:Nat)-a+j+6*t) := by
    obtain ⟨i, l, l', m⟩ : ∃ i, 120 ≤ i ∧ i < 148 ∧ t%28 = (T+(S+b)+i)%28 :=
      ⟨120+(t+28*(T+S+b+120)-(T+S+b+120))%28, by omega⟩
    have v := lanes h (T := T+(S+b)) (a := a+(S+b))
      (fun t => by rw [Nat.add_assoc, Nat.add_assoc a]; exact o _) (j-(a+(S+b)+i)) i
    rw [show a+(S+b)+i+(j-(a+(S+b)+i)) = j by omega,
      lane_congr (d' := fun t => decide ((t+r)%4 ≠ 0)) _ i i fun n _ => hr _ (by omega),
      lane_word] at v
    rw [eq_of_mod_eq (f := fun t => s t j) (per j (by omega)) ht (show S ≤ T+(S+b)+i by omega) m, v]
    exact Q_congr (by omega)
  have all (n : Nat) : ∀ t : Nat, S ≤ t → ∀ j : Nat, b ≤ j → 2 ≤ j → a+(S+b)+150 ≤ j+n →
      s t j = Q (7*r-6*T-7*(S+b:Nat)-a+j+6*t) := by
    induction n with
    | zero => exact fun t ht j _ _ hj => far t ht j hj
    | succ n ih =>
      intro t ht j hb hj hn
      obtain ⟨j, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
      rw [← per _ hb t ht]
      refine (next_column h (z := 7*r-6*T-7*(S+b:Nat)-a) (u := t) (t := t+28) (fun v hv => ?_)
        (fun v hv => ?_)
        (Nat.le_trans (Nat.add_le_add_left (wait_le _) t) (by omega))).trans (Q_congr (by omega))
      · exact ih v (by omega) (j+3) (by omega) (by omega) (by omega)
      · exact ih v (by omega) (j+4) (by omega) (by omega) (by omega)
  exact fun t ht j hb hj => all _ t ht j hb hj (Nat.le_add_left _ _)

/-! ### Rows between a wall and a black diagonal -/

/-- A row that grows west by a black cell a tick: `s t 0` is the wall, `s t (n+t)` the last cell, and
the cells strictly between them obey the rule. -/
structure Grows (n : Nat) (s : Nat → Nat → Bool) : Prop where
  last : ∀ t, s t (n+t) = true
  rule : ∀ t j, j+1 < n+t → s (t+1) (j+1) = xor (s t (j+2)) (s t (j+1) || s t j)

/-- The cells that two columns determine to the west. -/
private def out (s : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, t => s t 0
  | 1, t => s t 1
  | j+2, t => xor (out s (j+1) (t+1)) (out s (j+1) t || out s j t)

private theorem out_ok (h : Grows n s) : ∀ j t, j ≤ n+t → out s j t = s t j
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | j+2, t, hj => by
    rw [out, out_ok h (j+1) (t+1) (by omega), out_ok h (j+1) t (by omega), out_ok h j t (by omega),
      h.rule t j (by omega), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- A column with the word, which should read the letter `q`, goes on for `n` ticks beside a column with
the cell `x` that stands beside a wall of the colour `w`. -/
private def lasts (w : Bool) : Nat → Nat → Bool → Bool
  | 0, _, _ => true
  | n+1, q, x => Q (q+6) == xor (Q (q+1)) (Q q || x) && lasts w n (q+6) (xor (Q q) (x || w))

/-- If the wall has one colour from some tick on, no other column has, and no two neighbouring columns
repeat together after fewer than 36 ticks. -/
theorem beside_wall (h : Grows n s) {w : Bool} (wall : ∀ t, W ≤ t → s t 0 = w) :
    (∀ b S c, ∃ t, S ≤ t ∧ s t (b+1) ≠ c) ∧ ∀ b S p, 0 < p → Pair s b S p → 36 ≤ p := by
  have west : West fun t j => out s j t := fun t j => by
    change _ = xor (xor _ _) _
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have o (t : Nat) : out s (n+t) (0+t) = true := by
    rw [Nat.zero_add, out_ok h _ _ (Nat.le_refl _), h.last]
  have pairs (b S p : Nat) (hp : 0 < p) (e : Pair s b S p) : 36 ≤ p := by
    refine Nat.le_of_not_lt fun lt => ?_
    obtain ⟨-, z, all⟩ := pair_below_36 (s := fun t j => out s j t) west o hp lt (b := b) (S := S+b+1)
      fun t ht => by
      simp only [out_ok h b t (by omega), out_ok h b (t+p) (by omega), out_ok h (b+1) t (by omega),
        out_ok h (b+1) (t+p) (by omega)]
      exact e t (by omega)
    have near (k : Nat) : ∀ t : Nat, S+b+1+2*k ≤ t → ∀ j : Nat, 2 ≤ j → b ≤ j+k →
        out s j t = Q (z+j+6*t) := by
      induction k with
      | zero => exact fun t ht j hj hb => all t ht j hb hj
      | succ k ih =>
        intro t ht j hj hb
        obtain ⟨j, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
        exact next_column (s := fun t j => out s j t) west (u := S+b+1+2*k)
          (fun v hv => ih v hv (j+3) (by omega) (by omega))
          (fun v hv => ih v hv (j+4) (by omega) (by omega))
          (Nat.le_trans (Nat.add_le_add_left (wait_le _) _) (by omega))
    have check : ∀ w, ∀ q, q < 28 → ∀ x, lasts w 11 q x = false := by decide +kernel
    have go (m : Nat) : ∀ (t q : Nat), S+b+1+2*b+W ≤ t → (q:Int)%28 = (z+2+6*t)%28 →
        lasts w m q (s t 1) = true := by
      induction m with
      | zero => exact fun _ _ _ _ => rfl
      | succ m ih =>
        intro t q ht hq
        have u := near b t (by omega) 2 (by omega) (by omega)
        have v := near b t (by omega) 3 (by omega) (by omega)
        have u' := near b (t+1) (by omega) 2 (by omega) (by omega)
        have l := west t 1
        have l' := west t 0
        simp only [Nat.reduceAdd, Nat.zero_add] at l l'
        rw [u, v, u'] at l
        rw [u, show out s 0 t = w from wall t (by omega)] at l'
        rw [lasts, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rw [show s t 1 = out s 1 t from rfl,
            Q_congr (i := q+6) (j := z+(2:Nat)+6*(t+1:Nat)) (by omega), l,
            Q_congr (i := q+1) (j := z+(3:Nat)+6*t) (by omega),
            Q_congr (i := q) (j := z+(2:Nat)+6*t) (by omega)]
        · rw [show xor (Q q) (s t 1 || w) = s (t+1) 1 by
            rw [Q_congr (i := q) (j := z+(2:Nat)+6*t) (by omega)]; exact l'.symm]
          exact ih (t+1) (q+6) (by omega) (by omega)
    have := go 11 (S+b+1+2*b+W) ((z+2+6*(S+b+1+2*b+W:Nat))%28).toNat (Nat.le_refl _) (by omega)
    rw [check w _ (by omega)] at this
    cases this
  refine ⟨fun b S c => ?_, pairs⟩
  cases b with
  | zero =>
    refine Classical.byContradiction fun no => ?_
    have all (t : Nat) (ht : S ≤ t) : s t 1 = c := Decidable.byContradiction fun e => no ⟨t, ht, e⟩
    have := pairs 0 (S+W) 1 (by omega) fun t ht =>
      ⟨by rw [wall _ (by omega), wall t (by omega)], by rw [all _ (by omega), all t (by omega)]⟩
    omega
  | succ b =>
    obtain ⟨t, ht, e⟩ := never_constant (s := fun t j => out s j t) west o b (S+b+2) c
    exact ⟨t, by omega, by rwa [← out_ok h (b+2) t (by omega)]⟩

/-! ### Rows with the period 36 -/

/-- The columns `j` and `j+1` beside a wall of the colour `w`, as words of 36 ticks. -/
private def words (w : Bool) : Nat → Nat × Nat
  | 0 => (if w then 2^36-1 else 0, if w then 58508992780 else 32592866161)
  | j+1 => ((words w j).2, ((words w j).2/2+(words w j).2%2*2^35) ^^^ ((words w j).1 ||| (words w j).2))

/-- A growing row that repeats after 36 ticks. From the place 24 on it is a tile. -/
private def row (w : Bool) (t j : Nat) : Bool :=
  if j < 24 then (words w j).1.testBit (t%36) else tile36 t ((if w then 11 else 20)-j)

private theorem row_congr (w : Bool) {t u : Nat} (j : Nat) (h : t%36 = u%36) :
    row w t j = row w u j := by
  unfold row tile36
  rw [h, show ((t:Int)+((if w then 11 else 20)-j))%36 = (u+((if w then 11 else 20)-j))%36 by omega,
    show t%3 = u%3 by omega]

/-- Beside a wall of either colour there is a growing row all of whose columns repeat after 36 ticks. -/
theorem wall_36 (w : Bool) : ∃ n s, Grows n s ∧ (∀ t, s t 0 = w) ∧ ∀ t j, s (t+36) j = s t j := by
  refine ⟨if w then 9 else 18, row w, ⟨fun t => ?_, fun t j _ => ?_⟩, fun t => ?_,
    fun t j => row_congr w j (by omega)⟩
  · have key : ∀ w : Bool, ∀ t, t < 15 → row w t ((if w then 9 else 18)+t) = true := by decide +kernel
    by_cases c : t < 15
    · exact key w t c
    · have edge : ∀ r, r < 3 → Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3*2+r) = true := by
        decide +kernel
      rw [row, ite_eq_right (by split <;> omega), tile36, ← edge (t%3) (by omega)]
      congr 2; split <;> omega
  · by_cases c : j < 24
    · have key : ∀ w, ∀ t, t < 36 → ∀ j, j < 24 →
          row w (t+1) (j+1) = xor (row w t (j+2)) (row w t (j+1) || row w t j) := by decide +kernel
      have := key w (t%36) (by omega) j c
      rwa [row_congr w (t := t%36+1) (u := t+1) _ (by omega),
        row_congr w (t := t%36) (u := t) _ (by omega),
        row_congr w (t := t%36) (u := t) _ (by omega),
        row_congr w (t := t%36) (u := t) _ (by omega)] at this
    · have far (t i : Nat) (hi : 24 ≤ i) : row w t i = tile36 t ((if w then 11 else 20)-i) :=
        ite_eq_right (by omega)
      have := tile36_rule t ((if w then 11 else 20)-(j+1:Nat))
      rwa [show ((if w then 11 else 20)-(j+1:Nat)-1 : Int) = (if w then 11 else 20)-(j+2:Nat) by omega,
        show ((if w then 11 else 20)-(j+1:Nat)+1 : Int) = (if w then 11 else 20)-j by omega,
        ← far _ _ (by omega), ← far _ _ (by omega), ← far _ _ (by omega), ← far _ _ (by omega)] at this
  · have key : ∀ w, ∀ t, t < 36 → row w t 0 = w := by decide +kernel
    rw [row_congr w (u := t%36) 0 (by omega), key w _ (by omega)]

end Ruliology.CellularAutomata.Rule30BlackDiagonal
