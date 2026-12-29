module
public import Ruliology.CellularAutomata.Rule30StrikePeriods
public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
# Rule 30: the clusters that meet the right edge of the single seed

Every cell `(a, a)` of the right edge is black. This module follows the strikes that start there
(`Rule30Strikes`) and asks when two neighbours `(a, a)` and `(a + 1, a + 1)` lie in different clusters:
then `a` is a split. After `d` steps every strike from the edge is `d` cells west of it, in row
`arrival a d`.

* `edge_between`, `edge_order`: the edge cells of one cluster are consecutive, and the clusters that
  meet the edge keep their order in every row.
* `arrival_succ`, `arrival_add`: the colours of right diagonal `d + 1` decide step `d + 1`. So the
  picture of the first `d` steps repeats with every period `P` of the first `d` right diagonals.
* `count_apart`: among any `P` consecutive edge cells, those whose strike is still apart from the next
  one after `d` steps are as many as the rows modulo `P` that the strikes occupy, and `occupied_succ`
  gives these rows step by step.
* `splits_le`: at most 41,714 of any 262,144 consecutive edge cells are splits, fewer than 16 in 100.
* `cut_split`, `cut_mod_eight`: the number `E` of strikes from the edge with period `P`
  (`Rule30StrikePeriods.edge_cut`) ends at a split, and it is `0`, `2` or `4` modulo 8.

`Rule30StrikePeriods.seed_confined_iff_cuts` needs these numbers `E` to be unbounded for the powers of
two. That is open, and so is whether the share of splits tends to zero.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30StrikeEdge
open Rule30Realization (evol seed evol_seed)
open Rule30Diagonals (R R_zero R_one_succ R_step)
open Rule30ZeroWallDiagonals (countBelow countBelow_succ_pos countBelow_succ_neg countBelow_congr
  countBelow_add countBelow_le_of_imp)
open Rule30Strikes
open Rule30StrikePeriods

/-! ### The launches of the right edge -/

/-- The row in which the strike from the edge cell `(a, a)` is after `d` steps. It is then `d` cells
west of the edge. -/
def arrival (a d : Nat) : Nat := (strike seed (a, a) d).1

/-- The strike from an edge cell, cell by cell. -/
theorem strike_edge (a d : Nat) : strike seed (a, a) d = (arrival a d, (arrival a d : Int) - d) := by
  have := strike_level (x := seed) (a, a) d
  exact Prod.ext rfl (by simp only [arrival] at *; omega)

/-- The next step stays in its row where right diagonal `d + 1` is black and goes one row down where
it is white. -/
theorem arrival_succ (a d : Nat) : arrival a (d + 1) =
    if R (d + 1) (arrival a d) then arrival a d else arrival a d + 1 := by
  have c : evol seed (arrival a d) ((arrival a d : Int) - d - 1) = R (d + 1) (arrival a d) := by
    rw [evol_seed]; unfold R; congr 1; omega
  show (next seed (strike seed (a, a) d)).1 = _
  rw [strike_edge]
  unfold next
  simp only [c]
  split <;> rfl

/-- Strikes from the edge keep their order. -/
theorem arrival_mono {a b : Nat} (h : a ≤ b) (d : Nat) : arrival a d ≤ arrival b d :=
  strike_order (by simp) h d

/-- Two edge cells lie in one cluster exactly when their strikes are in one row after equally many
steps. -/
theorem edge_linked_iff (a b : Nat) :
    Linked (Black seed) (a, a) (b, b) ↔ ∃ d, arrival a d = arrival b d := by
  rw [linked_iff_meet (edge_black a) (edge_black b)]
  constructor
  · rintro ⟨m, n, e⟩
    rw [strike_edge, strike_edge] at e
    have h := congrArg Prod.fst e
    have h' := congrArg Prod.snd e
    simp only at h h'
    obtain rfl : m = n := by omega
    exact ⟨m, h⟩
  · rintro ⟨d, e⟩
    exact ⟨d, d, by rw [strike_edge, strike_edge, e]⟩

/-- The edge cells `(a, a)` and `(a + 1, a + 1)` lie in different clusters. -/
def Split (a : Nat) : Prop := ¬Linked (Black seed) (a, a) (a + 1, (a + 1 : Nat))

/-- The edge cells of one cluster are consecutive. So the edge cells `0, …, n` meet one cluster more
than there are splits below `n`. -/
theorem edge_between {a b : Nat} (h : a ≤ b) :
    Linked (Black seed) (a, a) (b, b) ↔ ∀ c, a ≤ c → c < b → ¬Split c := by
  constructor
  · intro l c hc hb s
    have one := cluster_convex l (edge_black c) hc (by simp only; omega) (by simp only; omega)
      (by simp only; omega)
    have two := cluster_convex l (edge_black (c + 1)) (by simp only; omega) (by simp only; omega) hb
      (by simp only; omega)
    exact s (one.symm.trans two)
  · intro all
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction n with
    | zero => exact .refl (edge_black a)
    | succ n ih =>
      have := Classical.not_not.1 (all (a + n) (by omega) (by omega))
      exact (ih fun c h h' => all c h (by omega)).trans this

/-- Clusters that meet the edge keep their order: where both have cells in a row, the later one lies
to the east. -/
theorem edge_order {a b u : Nat} {y z : Int} (h : a ≤ b) (ne : ¬Linked (Black seed) (a, a) (b, b))
    (la : Linked (Black seed) (a, a) (u, y)) (lb : Linked (Black seed) (b, b) (u, z)) : y < z :=
  Int.lt_of_not_ge fun le =>
    ne (clusters_ordered la lb h (by simp only; omega) (Nat.le_refl _) le)

/-! ### Counting splits by the rows that the strikes still occupy -/

/-- `P` is a period of the right diagonals `1, …, d`. -/
def Clock (P d : Nat) : Prop := ∀ j t, 1 ≤ j → j ≤ d → R j (t + P) = R j t

/-- Launching a whole number of periods later moves the first `d` steps down by as many rows. -/
theorem arrival_add {P d : Nat} (clock : Clock P d) (a : Nat) :
    ∀ k, arrival (a + k * P) d = arrival a d + k * P := by
  have one : ∀ a, arrival (a + P) d = arrival a d + P := by
    intro a
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [arrival_succ, arrival_succ, ih fun j t h h' => clock j t h (by omega),
        clock _ _ (by omega) (Nat.le_refl _)]
      split <;> omega
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, one, ih]; omega

/-- A merger within `d` steps repeats with every period of the first `d` right diagonals. -/
theorem merged_add {P d a : Nat} (clock : Clock P d) (h : arrival a d = arrival (a + 1) d) (k : Nat) :
    ¬Split (a + k * P) := fun s => s ((edge_linked_iff _ _).2
  ⟨d, by rw [arrival_add clock, show a + k * P + 1 = a + 1 + k * P by omega, arrival_add clock, h]⟩)

/-- After `d` steps some strike from the edge is in a row congruent to `r` modulo `P`. -/
def Occupied (P d r : Nat) : Prop := ∃ a, arrival a d % P = r

/-- The occupied rows after one more step. A strike stays where right diagonal `d + 1` is black and
moves on by one row where it is white. -/
theorem occupied_succ {P d r : Nat} (clock : Clock P (d + 1)) :
    Occupied P (d + 1) r ↔ (Occupied P d r ∧ R (d + 1) r = true) ∨
      ∃ s, Occupied P d s ∧ R (d + 1) s = false ∧ (s + 1) % P = r := by
  have color : ∀ t, R (d + 1) (t % P) = R (d + 1) t := by
    intro t
    have loop : ∀ k s, R (d + 1) (s + k * P) = R (d + 1) s := by
      intro k s
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, clock _ _ (by omega) (Nat.le_refl _), ih]
    have := loop (t / P) (t % P)
    rw [Nat.mod_add_div'] at this; exact this.symm
  constructor
  · rintro ⟨a, h⟩
    rw [arrival_succ] at h
    split at h
    · exact .inl ⟨⟨a, h⟩, by rw [← h, color]; assumption⟩
    · refine .inr ⟨_, ⟨a, rfl⟩, by rw [color]; simpa using ‹¬R (d + 1) (arrival a d) = true›, ?_⟩
      rw [Nat.mod_add_mod]; exact h
  · rintro (⟨⟨a, h⟩, c⟩ | ⟨s, ⟨a, rfl⟩, c, h⟩)
    · refine ⟨a, ?_⟩
      rw [← h, color] at c
      rw [arrival_succ, ite_eq_left c]; exact h
    · refine ⟨a, ?_⟩
      rw [color] at c
      rw [arrival_succ, ite_eq_right (by simp [c]), ← h, Nat.mod_add_mod]

private theorem count_values (d : Nat) : ∀ n,
    countBelow (fun a => arrival a d ≠ arrival (a + 1) d) n =
      countBelow (fun v => ∃ a, arrival a d = arrival 0 d + v) (arrival n d - arrival 0 d)
  | 0 => by simp [countBelow]
  | n + 1 => by
    have ih := count_values d n
    have base := arrival_mono (Nat.zero_le n) d
    have step : arrival n d ≤ arrival (n + 1) d := arrival_mono (Nat.le_succ n) d
    by_cases h : arrival n d = arrival (n + 1) d
    · rw [countBelow_succ_neg (by simpa using h), ih, ← h]
    · obtain ⟨m, hm⟩ : ∃ m, arrival (n + 1) d = arrival n d + (1 + m) :=
        ⟨arrival (n + 1) d - arrival n d - 1, by have := Nat.lt_of_le_of_ne step h; omega⟩
      have gap : ∀ m', m' ≤ m → countBelow (fun v => ∃ a, arrival a d = arrival 0 d +
          (arrival n d - arrival 0 d + v)) (1 + m') = 1 := by
        intro m' hm'
        induction m' with
        | zero =>
          exact countBelow_succ_pos (P := fun v => ∃ a, arrival a d = arrival 0 d +
            (arrival n d - arrival 0 d + v)) ⟨n, by omega⟩
        | succ m' ih' =>
          rw [show 1 + (m' + 1) = 1 + m' + 1 by omega, countBelow_succ_neg, ih' (by omega)]
          rintro ⟨a, ha⟩
          by_cases le : a ≤ n
          · have := arrival_mono le d; omega
          · have := arrival_mono (show n + 1 ≤ a by omega) d; omega
      rw [countBelow_succ_pos h, ih, hm,
        show arrival n d + (1 + m) - arrival 0 d = arrival n d - arrival 0 d + (1 + m) by omega,
        countBelow_add, gap m (Nat.le_refl _)]

private theorem count_cycle (Q : Nat → Prop) {P : Nat} (pos : 0 < P) (c : Nat) :
    countBelow (fun v => Q ((c + v) % P)) P = countBelow Q P := by
  have lt := Nat.mod_lt c pos
  have a := countBelow_add (fun v => Q ((c + v) % P)) (P - c % P) (c % P)
  have b := countBelow_add Q (c % P) (P - c % P)
  rw [Nat.sub_add_cancel (Nat.le_of_lt lt)] at a
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt)] at b
  rw [a, b, Nat.add_comm]
  congr 1
  · refine countBelow_congr _ fun v hv => ?_
    rw [show c + (P - c % P + v) = v + (c / P + 1) * P by
      have := Nat.div_add_mod' c P; rw [Nat.succ_mul]; omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  · refine countBelow_congr _ fun v hv => ?_
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show v < P by omega), Nat.mod_eq_of_lt (by omega)]

/-- Let `P` be a period of the right diagonals `1, …, d`. Among any `n * P` consecutive edge cells,
those whose strike is in another row than the next one after `d` steps are `n` times as many as the
occupied rows modulo `P`. -/
theorem count_apart {P d : Nat} (pos : 0 < P) (clock : Clock P d) (m n : Nat) :
    countBelow (fun i => arrival (m + i) d ≠ arrival (m + i + 1) d) (n * P) =
      n * countBelow (Occupied P d) P := by
  have one : countBelow (fun a => arrival a d ≠ arrival (a + 1) d) P = countBelow (Occupied P d) P := by
    have e := arrival_add clock 0 1
    rw [Nat.one_mul, Nat.zero_add] at e
    rw [count_values, e, Nat.add_sub_cancel_left, ← count_cycle (Occupied P d) pos (arrival 0 d)]
    refine countBelow_congr _ fun v hv => ⟨fun ⟨a, h⟩ => ⟨a, by rw [h]⟩, fun ⟨a, h⟩ => ?_⟩
    -- move `a` by whole periods into the window that starts at `arrival 0 d`
    have da := Nat.div_add_mod' (arrival a d) P
    have dv := Nat.div_add_mod' (arrival 0 d + v) P
    rw [h] at da
    by_cases le : arrival a d ≤ arrival 0 d + v
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.div_le_div_right (c := P) le)
      refine ⟨a + k * P, ?_⟩
      rw [arrival_add clock]; rw [hk, Nat.add_mul] at dv; omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
        (Nat.div_le_div_right (c := P) (Nat.le_of_not_le le))
      rw [hk, Nat.add_mul] at da
      have ek := arrival_add clock 0 k
      rw [Nat.zero_add] at ek
      by_cases big : k * P ≤ a
      · have ea := arrival_add clock (a - k * P) k
        rw [Nat.sub_add_cancel big] at ea
        exact ⟨a - k * P, by omega⟩
      · have := arrival_mono (Nat.le_of_not_le big) d
        exact ⟨0, by omega⟩
  have turn : ∀ a, (arrival (a % P) d ≠ arrival (a % P + 1) d) ↔ arrival a d ≠ arrival (a + 1) d := by
    intro a
    have e := arrival_add clock (a % P) (a / P)
    have e' := arrival_add clock (a % P + 1) (a / P)
    rw [show a % P + 1 + a / P * P = a % P + a / P * P + 1 by omega] at e'
    rw [Nat.mod_add_div'] at e e'
    omega
  induction n with
  | zero => simp [countBelow]
  | succ n ih =>
    rw [Nat.succ_mul, countBelow_add, ih, Nat.succ_mul, ← one,
      ← count_cycle (fun a => arrival a d ≠ arrival (a + 1) d) pos (m + n * P)]
    congr 1
    refine countBelow_congr _ fun i _ => ?_
    rw [← Nat.add_assoc]
    exact (turn _).symm

/-! ### A whole period of rows as one number

Bit `t` of a number stands for row `t` modulo `2 ^ E`. One right diagonal is then one number, and so is
the set of occupied rows. -/

/-- Place `t` has the parity of the `2 ^ n` bits of `y` that end there. -/
private def smear (y : Nat) : Nat → Nat
  | 0 => y
  | n + 1 => smear y n ^^^ (smear y n <<< 2 ^ n)

/-- Place `t` has the parity of the bits of `g` below `t`. -/
private def below (E g : Nat) : Nat := smear (g <<< 1) E % 2 ^ 2 ^ E

/-- The occupied rows `o` after a step on a diagonal with colours `c`. -/
private def advance (E o c : Nat) : Nat :=
  (o &&& c) ||| ((o ^^^ (o &&& c)) <<< 1 % 2 ^ 2 ^ E) ||| ((o ^^^ (o &&& c)) >>> (2 ^ E - 1))

/-- The number of ones of each number below 256, four bits each. -/
private def ones : Nat :=
  0x87767665766565547665655465545443766565546554544365545443544343327665655465545443 <<< 704 |||
  0x6554544354434332655454435443433254434332433232217665655465545443655454435443433265545443 <<< 352 |||
  0x5443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

private def pop : Nat → Nat → Nat
  | 0, x => (ones >>> (4 * x)) % 16
  | n + 1, x => pop n (x % 2 ^ (8 * 2 ^ n)) + pop n (x >>> (8 * 2 ^ n))

/-- From two neighbouring diagonals and the occupied rows, `k` steps on: every new diagonal has
period `2 ^ E`, and in the end `total` rows are occupied. -/
private def scan (E n total : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, o => pop n o == total
  | k + 1, a, b, o =>
    ((below E (b ||| a)).testBit (2 ^ E - 1) == (b ||| a).testBit (2 ^ E - 1)) &&
      scan E n total k b (below E (b ||| a)) (advance E o (below E (b ||| a)))

private theorem smear_bit {x g : Nat → Bool} (h0 : x 0 = false) (hx : ∀ t, x (t + 1) = (x t ^^ g t))
    {y N : Nat} (hy : ∀ t, t < N → y.testBit t = g t) :
    ∀ n t, t < N → (smear (y <<< 1) n).testBit t = (x t ^^ x (t - 2 ^ n)) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | zero => simp [smear, h0]
    | succ t =>
      rw [smear, Nat.testBit_shiftLeft, Nat.add_sub_cancel, hy t (by omega), hx]
      cases x t <;> cases g t <;> simp
  | succ n ih =>
    intro t ht
    rw [smear, Nat.testBit_xor, Nat.testBit_shiftLeft, ih t ht,
      ih (t - 2 ^ n) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ht),
      show t - 2 ^ n - 2 ^ n = t - 2 ^ (n + 1) by rw [Nat.pow_succ]; omega]
    by_cases h : 2 ^ n ≤ t
    · simp only [ge_iff_le, h, decide_true, Bool.true_and]
      cases x t <;> cases x (t - 2 ^ n) <;> simp
    · rw [show t - 2 ^ n = 0 by omega, show t - 2 ^ (n + 1) = 0 by rw [Nat.pow_succ]; omega]
      simp [h]

private theorem below_bit {x g : Nat → Bool} (h0 : x 0 = false) (hx : ∀ t, x (t + 1) = (x t ^^ g t))
    {y E : Nat} (hy : ∀ t, t < 2 ^ E → y.testBit t = g t) {t : Nat} (ht : t < 2 ^ E) :
    (below E y).testBit t = x t := by
  rw [below, Nat.testBit_mod_two_pow, smear_bit h0 hx hy E t ht,
    Nat.sub_eq_zero_of_le (Nat.le_of_lt ht)]
  simp [ht, h0]

/-- The diagonal before `d`, white before the edge itself. -/
private def prev : Nat → Nat → Bool
  | 0, _ => false
  | d + 1, t => R d t

private theorem R_accum (d t : Nat) : R (d + 1) (t + 1) = (R (d + 1) t ^^ (R d t || prev d t)) := by
  cases d with
  | zero => rw [R_one_succ, R_zero]; simp [prev]
  | succ d => exact R_step d t

private theorem R_start (d : Nat) : R (d + 1) 0 = false := by
  simp only [R, Rule30Jen.cell, decide_eq_false_iff_not]; omega

private structure Good (E d a b o : Nat) : Prop where
  clock : Clock (2 ^ E) d
  west : ∀ t, t < 2 ^ E → a.testBit t = prev d t
  here : ∀ t, t < 2 ^ E → b.testBit t = R d t
  rows : ∀ r, o.testBit r = true ↔ r < 2 ^ E ∧ Occupied (2 ^ E) d r

private theorem Good.next {E d a b o : Nat} (g : Good E d a b o)
    (even : (below E (b ||| a)).testBit (2 ^ E - 1) = (b ||| a).testBit (2 ^ E - 1)) :
    Good E (d + 1) b (below E (b ||| a)) (advance E o (below E (b ||| a))) := by
  have pos := Nat.two_pow_pos E
  have drive : ∀ t, t < 2 ^ E → (b ||| a).testBit t = (R d t || prev d t) := fun t ht => by
    rw [Nat.testBit_or, g.here t ht, g.west t ht]
  have bit : ∀ t, t < 2 ^ E → (below E (b ||| a)).testBit t = R (d + 1) t := fun t ht =>
    below_bit (R_start d) (R_accum d) drive ht
  have same : ∀ t, (R d (t + 2 ^ E) || prev d (t + 2 ^ E)) = (R d t || prev d t) := by
    intro t
    have edge : ∀ j, j ≤ d → R j (t + 2 ^ E) = R j t := fun j hj => by
      cases j with
      | zero => rw [R_zero, R_zero]
      | succ j => exact g.clock _ t (by omega) hj
    rw [edge d (Nat.le_refl _)]
    cases d with
    | zero => rfl
    | succ d => rw [show prev (d + 1) = R d from rfl, edge d (by omega)]
  have close : R (d + 1) (2 ^ E) = false := by
    rw [bit _ (by omega), drive _ (by omega)] at even
    have := R_accum d (2 ^ E - 1)
    rw [Nat.sub_add_cancel pos, even] at this
    simpa using this
  have turn : ∀ t, R (d + 1) (t + 2 ^ E) = R (d + 1) t := by
    intro t
    induction t with
    | zero => rw [Nat.zero_add, close, R_start]
    | succ t ih => rw [show t + 1 + 2 ^ E = t + 2 ^ E + 1 by omega, R_accum, R_accum, ih, same]
  have clock : Clock (2 ^ E) (d + 1) := fun j t h h' => by
    by_cases e : j = d + 1
    · rw [e]; exact turn t
    · exact g.clock j t h (by omega)
  refine ⟨clock, g.here, bit, fun r => ?_⟩
  have out : ∀ s, 2 ^ E ≤ s → o.testBit s = false := fun s hs => by
    cases h : o.testBit s with
    | false => rfl
    | true => have := ((g.rows s).1 h).1; omega
  have small : ∀ s, Occupied (2 ^ E) d s → s < 2 ^ E := fun s ⟨a, h⟩ => by
    rw [← h]; exact Nat.mod_lt _ pos
  have moved : ∀ s, (o ^^^ (o &&& below E (b ||| a))).testBit s = true ↔
      Occupied (2 ^ E) d s ∧ R (d + 1) s = false := by
    intro s
    rw [Nat.testBit_xor, Nat.testBit_and]
    by_cases hs : s < 2 ^ E
    · have r := g.rows s
      rw [bit s hs]
      cases h : o.testBit s <;> rw [h] at r <;> cases R (d + 1) s <;> simp_all
    · rw [out s (by omega)]
      simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
      exact fun h => hs (small s h.1)
  have stay : (o &&& below E (b ||| a)).testBit r = true ↔
      r < 2 ^ E ∧ Occupied (2 ^ E) d r ∧ R (d + 1) r = true := by
    rw [Nat.testBit_and, Bool.and_eq_true, g.rows]
    constructor
    · rintro ⟨⟨h, h'⟩, c⟩; exact ⟨h, h', by rwa [bit r h] at c⟩
    · rintro ⟨h, h', c⟩; exact ⟨⟨h, h'⟩, by rwa [bit r h]⟩
  rw [occupied_succ clock, advance, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
    stay, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true,
    Bool.and_eq_true, moved, moved, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ((⟨h, h', c⟩ | ⟨h, l, h', c⟩) | ⟨h', c⟩)
    · exact ⟨h, .inl ⟨h', c⟩⟩
    · exact ⟨h, .inr ⟨r - 1, h', c, by rw [Nat.sub_add_cancel l, Nat.mod_eq_of_lt h]⟩⟩
    · have := small _ h'
      obtain rfl : r = 0 := by omega
      exact ⟨pos, .inr ⟨_, h', c, by rw [Nat.add_zero, Nat.sub_add_cancel pos, Nat.mod_self]⟩⟩
  · rintro ⟨h, ⟨h', c⟩ | ⟨s, h', c, e⟩⟩
    · exact .inl (.inl ⟨h, h', c⟩)
    · have hs := small s h'
      by_cases top : s = 2 ^ E - 1
      · rw [top, Nat.sub_add_cancel pos, Nat.mod_self] at e
        subst e
        exact .inr ⟨by rwa [Nat.add_zero, ← top], by rwa [Nat.add_zero, ← top]⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at e
        subst e
        exact .inl (.inr ⟨h, by omega, by simpa using h', by simpa using c⟩)

private theorem ones_ok : ∀ x, x < 256 → (ones >>> (4 * x)) % 16 =
    (x.testBit 0).toNat + (x.testBit 1).toNat + (x.testBit 2).toNat + (x.testBit 3).toNat +
      (x.testBit 4).toNat + (x.testBit 5).toNat + (x.testBit 6).toNat + (x.testBit 7).toNat := by
  decide +kernel

private theorem pop_eq : ∀ n x, (∀ i, 8 * 2 ^ n ≤ i → x.testBit i = false) →
    pop n x = countBelow (fun i => x.testBit i = true) (8 * 2 ^ n)
  | 0, x, h => by
    have small : x < 2 ^ 8 := Nat.lt_pow_two_of_testBit x fun i hi => h i (by simpa using hi)
    have toNat : ∀ (b : Bool) [Decidable (b = true)], (if b = true then 1 else 0) = b.toNat := by
      intro b _; cases b <;> simp
    rw [pop, ones_ok x small]
    simp only [Nat.pow_zero, Nat.mul_one, countBelow, toNat, Nat.zero_add]
  | n + 1, x, h => by
    have e : 8 * 2 ^ (n + 1) = 8 * 2 ^ n + 8 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [pop, e, countBelow_add, pop_eq n, pop_eq n]
    · congr 1
      · refine countBelow_congr _ fun i hi => ?_
        rw [Nat.testBit_mod_two_pow]; simp [hi]
      · refine countBelow_congr _ fun i _ => ?_
        rw [Nat.testBit_shiftRight]
    · intro i hi; rw [Nat.testBit_shiftRight]; exact h _ (by omega)
    · intro i hi; rw [Nat.testBit_mod_two_pow]; simp [Nat.not_lt.2 hi]

private theorem scan_sound {E n total : Nat} (size : 8 * 2 ^ n = 2 ^ E) : ∀ k d a b o,
    Good E d a b o → scan E n total k a b o = true →
      Clock (2 ^ E) (d + k) ∧ countBelow (Occupied (2 ^ E) (d + k)) (2 ^ E) = total
  | 0, d, a, b, o, g, h => by
    refine ⟨g.clock, ?_⟩
    rw [scan, beq_iff_eq, pop_eq n o, size] at h
    · rw [← h]
      exact countBelow_congr _ fun r hr => ⟨fun q => (g.rows r).2 ⟨hr, q⟩, fun q => ((g.rows r).1 q).2⟩
    · intro i hi
      cases c : o.testBit i with
      | false => rfl
      | true => have := ((g.rows i).1 c).1; omega
  | k + 1, d, a, b, o, g, h => by
    rw [scan, Bool.and_eq_true, beq_iff_eq] at h
    have := scan_sound size k (d + 1) _ _ _ (g.next h.1) h.2
    rwa [show d + 1 + k = d + (k + 1) by omega] at this

private theorem good_start (E : Nat) : Good E 0 0 (2 ^ 2 ^ E - 1) (2 ^ 2 ^ E - 1) := by
  refine ⟨fun j t h h' => by omega, fun t _ => by simp [prev], fun t ht => ?_, fun r => ?_⟩
  · rw [Nat.testBit_two_pow_sub_one, R_zero]; simpa using ht
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    refine ⟨fun h => ⟨h, r, Nat.mod_eq_of_lt h⟩, fun h => h.1⟩

private theorem count_of_scan {E n total d : Nat} (size : 8 * 2 ^ n = 2 ^ E)
    (h : scan E n total d 0 (2 ^ 2 ^ E - 1) (2 ^ 2 ^ E - 1) = true) :
    Clock (2 ^ E) d ∧ countBelow (Occupied (2 ^ E) d) (2 ^ E) = total := by
  simpa using scan_sound size d 0 _ _ _ (good_start E) h

private theorem scan_large : Clock (2 ^ 18) 47 ∧ countBelow (Occupied (2 ^ 18) 47) (2 ^ 18) = 41714 :=
  count_of_scan (n := 15) (by decide) (by decide +kernel)

/-- After 47 steps the strikes from the right edge occupy 41,714 of the 262,144 rows modulo `2 ^ 18`.
So among any 262,144 consecutive edge cells at most 41,714 are splits, fewer than 16 in 100. -/
theorem splits_le (m n : Nat) : countBelow (fun i => Split (m + i)) (n * 2 ^ 18) ≤ n * 41714 := by
  obtain ⟨clock, count⟩ := scan_large
  rw [← count, ← count_apart (Nat.two_pow_pos 18) clock m n]
  exact countBelow_le_of_imp _ fun i _ s e => s ((edge_linked_iff _ _).2 ⟨47, e⟩)

/-! ### Where the period cuts can lie -/

/-- A split `a` is `1`, `3` or `7` modulo 8. -/
theorem split_mod_eight {a : Nat} (s : Split a) : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 7 := by
  obtain ⟨clock, _⟩ := count_of_scan (E := 3) (n := 0) (total := 3) (d := 4) (by decide)
    (by decide +kernel)
  have merged : ∀ r, r < 8 → r % 8 ≠ 1 → r % 8 ≠ 3 → r % 8 ≠ 7 →
      arrival r 4 = arrival (r + 1) 4 := by decide +kernel
  apply Classical.byContradiction
  intro no
  have e := merged_add clock (merged (a % 8) (Nat.mod_lt _ (by decide)) (by omega) (by omega)
    (by omega)) (a / 8)
  rw [show a % 8 + a / 8 * 2 ^ 3 = a by omega] at e
  exact e s

/-- Let the strikes with period `P` from the right edge be the first `E` ones, as in
`Rule30StrikePeriods.edge_cut`. Then the last of them starts at a split. -/
theorem cut_split {P E : Nat} (pos : 0 < P) (cut : ∀ t : Nat, Follows seed (t, t) P ↔ t < E) :
    0 < E ∧ Split (E - 1) := by
  have first : Follows seed (0, 0) P := by
    refine (follows_iff_return seed_left (by decide) (edge_black 0) pos).2 ⟨0, fun z hz => ?_⟩
    change z ≤ 0 at hz
    change evol seed (0 + P) (z - P) = evol seed 0 z
    by_cases e : z = 0
    · subst e
      rw [Nat.zero_add, evol_seed, evol_seed, show (0 : Int) - P = ((0 : Nat) : Int) - P from rfl]
      exact Rule30Diagonals.D_zero P
    · rw [Rule30FiniteConfigs.evol_eq_false_of_lt seed_left _ _ (by omega),
        Rule30FiniteConfigs.evol_eq_false_of_lt seed_left _ _ (by omega)]
  have some := (cut 0).1 first
  refine ⟨some, fun l => ?_⟩
  rw [Nat.sub_add_cancel some] at l
  exact Nat.lt_irrefl _ ((cut E).1 ((linked_follows l P).1 ((cut (E - 1)).2 (by omega))))

/-- For every period `P` the number `E` of these strikes is `0`, `2` or `4` modulo 8. -/
theorem cut_mod_eight {P E : Nat} (pos : 0 < P) (cut : ∀ t : Nat, Follows seed (t, t) P ↔ t < E) :
    E % 8 = 0 ∨ E % 8 = 2 ∨ E % 8 = 4 := by
  obtain ⟨some, s⟩ := cut_split pos cut
  have := split_mod_eight s
  omega

end Ruliology.CellularAutomata.Rule30StrikeEdge
