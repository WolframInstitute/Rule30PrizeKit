module
public import Ruliology.CellularAutomata.Rule30ClockReach
public import Ruliology.CellularAutomata.Rule30DiagonalRuns
public import Ruliology.CellularAutomata.Rule30RootedWhiteReturns
public import Ruliology.CellularAutomata.Rule30Strikes

/-!
# Rule 30: the strikes that repeat, and their periods

The strike from a black cell moves left if the left neighbour is black and down otherwise
(`Rule30Strikes`), and the connected clusters of black cells are the trees of strikes that merge. Take
an initial row with a leftmost black cell. Its left diagonals settle into periodic words. This module
finds the strikes that settle with them. `Follows x q P` says that in the end the strike from `q` is
`P` rows down and `P` cells west after every `2 * P` steps, and `Confined x q` that it stays within a
bounded distance of the left edge of the picture.

* `return_iff_black_copy`, `follows_iff_return`: the strike has period `P` exactly when at one of its
  cells the row up to there returns `P` rows later, moved `P` cells west, and the black cells that the
  strike visits next decide this.
* `period_cut`: for each `P > 0` one diagonal that has turned white separates the strikes with period
  `P` from all others, from some row on.
* `confined_iff_dyadic`, `every_dyadic_period`: a strike is confined exactly when its periods are the
  multiples of a power of two, and every power of two occurs in every such row.
* `confined_iff_age`: an explicit test for one cell at a time. A strike is confined exactly when it
  visits a cell of diagonal `j` in row `2^j - 1` or later.
* `all_confined_iff_column`: every strike is confined exactly when infinitely many confined clusters
  meet a given column.
* `follows_iff_next_row`, `edge_cut`, `seed_confined_iff_cuts`: the strikes with period `P` are found
  row by row from below. On the right edge of the single seed they are the first `E`, and every strike
  of the seed is confined exactly when these numbers are unbounded for the powers of two.

Whether every strike of the single seed is confined is open.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30StrikePeriods
open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30FiniteDiagonals (Ld)
open Rule30AgedLeftDiagonals (PeriodFrom period_mul Ld_recurrence)
open Rule30Strikes

/-- The left diagonal of a cell: row plus column. -/
def diag (q : Cell) : Int := q.1 + q.2

/-- The row up to the tip `q` is the row `P` ticks later up to the tip moved `P` cells west. If the
initial row is white far to the west, this compares finitely many cells. -/
def PrefixReturn (x : Int → Bool) (q : Cell) (P : Nat) : Prop :=
  ∀ z, z ≤ q.2 → evol x (q.1 + P) (z - P) = evol x q.1 z

/-- The strike from `q` repeats in the end: `2 * P` steps later it is `P` rows down and `P` cells
west. -/
def Follows (x : Int → Bool) (q : Cell) (P : Nat) : Prop :=
  ∃ m, ∀ n, m ≤ n → strike x q (n + 2 * P) =
    ((strike x q n).1 + P, (strike x q n).2 - P)

/-- The strike from `q` stays within a bounded distance of the left edge of the picture. -/
def Confined (x : Int → Bool) (q : Cell) : Prop :=
  ∃ B : Int, ∀ n, diag (strike x q n) ≤ B

variable {x : Int → Bool}

/-! ### A prefix that returns once returns along the whole strike -/

private theorem prefix_tick {q : Cell} {P : Nat} (h : PrefixReturn x q P) (z : Int)
    (lt : z < q.2) : evol x (q.1 + 1 + P) (z - P) = evol x (q.1 + 1) z := by
  rw [show q.1 + 1 + P = q.1 + P + 1 by omega]
  show rule _ _ _ = rule _ _ _
  rw [show z - P - 1 = z - 1 - P by omega, show z - P + 1 = z + 1 - P by omega,
    h _ (by omega), h _ (by omega), h _ (by omega)]

private theorem prefix_step {q : Cell} {P : Nat} (b : Black x q) (h : PrefixReturn x q P) :
    PrefixReturn x (next x q) P := by
  unfold next
  split
  · exact fun z hz => h z (by simp only at hz; omega)
  · intro z hz
    change z ≤ q.2 at hz
    change evol x (q.1 + 1 + P) (z - P) = evol x (q.1 + 1) z
    by_cases e : z = q.2
    · have a : evol x (q.1 + P) (q.2 - P) = true := (h _ (Int.le_refl _)).trans b
      rw [e, show q.1 + 1 + P = q.1 + P + 1 by omega, below_black a, below_black b,
        show q.2 - P - 1 = q.2 - 1 - P by omega, h _ (by omega)]
    · exact prefix_tick h z (by omega)

/-- A returning prefix is inherited along the strike, also on the steps down, which add a diagonal. -/
theorem return_along {q : Cell} {P : Nat} (b : Black x q) (h : PrefixReturn x q P) :
    ∀ n, PrefixReturn x (strike x q n) P
  | 0 => h
  | n + 1 => prefix_step (strike_black b n) (return_along b h n)

private theorem return_later {q : Cell} {P : Nat} (h : PrefixReturn x q P) :
    ∀ n : Nat, PrefixReturn x (q.1 + n, q.2 - n) P
  | 0 => by simpa using h
  | n + 1 => by
    intro z hz
    exact prefix_tick (return_later h n) z (by simp only at *; omega)

/-! ### The strikes of the settled picture

`Ld x lo J` is the left diagonal `J` of a row whose leftmost black cell is at `lo`. -/

/-- For each lag `P` one diagonal `J` turns white for good, and the next one changes colour at lag
`P`. A black tip whose prefix returns at lag `P` lies west of `J`, and late enough every prefix up
to `J` returns. -/
theorem return_wall {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {P : Nat} (pos : 0 < P) :
    ∃ J T : Nat, J ≤ 2^P * 2^P ∧ (∀ t : Nat, T ≤ t → Ld x lo J t = false) ∧
      (∀ q, Black x q → PrefixReturn x q P → diag q < lo + J) ∧
      (∀ q : Cell, T ≤ q.1 → diag q ≤ lo + J → PrefixReturn x q P) ∧
      ∀ t, T ≤ t → Ld x lo (J+1) (t+P) = !Ld x lo (J+1) t := by
  obtain ⟨d, law, h0, clocks, same⟩ := Rule30ClockReach.recurrent_copy (Ld_recurrence left)
    (by simpa [Ld, evol] using root)
  have zero : ∀ t, d 0 t = true := by
    intro t; induction t with
    | zero => exact h0
    | succ t ih => exact (law.1 t).trans ih
  have one : ∀ t, d 1 t = true := by
    intro t
    rw [← (same 1).1 t (Nat.zero_le _), show t + 2^1 = t+1+1 by omega, law.2.1, zero]
    rfl
  have base : ∀ i, i ≤ 1 → PeriodFrom (d i) 0 P := by
    intro i hi t _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [zero, zero]
    · rw [one, one]
  obtain ⟨J, -, cap, per, white, flip⟩ :=
    Rule30RootedWhiteReturns.first_clock_loss law h0
      (fun i => ⟨2^i, Nat.two_pow_pos _, (same i).1⟩) pos (Nat.le_refl 1) base
  have early : 2^J ≤ 2^(J+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  refine ⟨J, 2^(J+1), by omega,
    fun t ht => ((same J).2 t (Nat.le_trans early ht)).symm.trans (white t), ?_, ?_, ?_⟩
  · intro q b r
    unfold diag
    have clock (i : Nat) (hi : lo + i ≤ q.1 + q.2) : PeriodFrom (Ld x lo i) q.1 P := by
      intro t ht
      have a := return_later r (t - q.1) (lo - t + i) (by simp only; omega)
      simp only [Nat.add_sub_of_le ht] at a
      unfold Ld
      rw [show lo - ((t + P : Nat) : Int) + i = lo - t + i - P by omega, a]
    by_cases h : lo + (J + 1 : Nat) ≤ q.1 + q.2
    · let t := q.1 + 2^(J+1)
      have e := flip t
      rw [(same _).2 _ (by unfold t; omega), (same _).2 _ (by unfold t; omega),
        clock (J+1) h t (Nat.le_add_right _ _)] at e
      revert e; cases Ld x lo (J+1) t <;> simp
    by_cases e : (q.1 : Int) + q.2 = lo + J
    · let k := 2^J
      have le : 2^J ≤ q.1 + k * P :=
        Nat.le_trans (Nat.le_mul_of_pos_right k pos) (Nat.le_add_left _ _)
      have w := ((same J).2 _ le).symm.trans (white _)
      rw [period_mul (clock J (by omega)) k q.1 (Nat.le_refl _)] at w
      unfold Ld at w
      rw [show lo - q.1 + J = q.2 by omega] at w
      exact absurd b (by unfold Black; rw [w]; decide)
    omega
  · intro q late west z hz
    unfold diag at west
    by_cases outside : z < lo - q.1
    · rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega),
        Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ outside]
    let i := (z - lo + q.1).toNat
    have le : i ≤ J := by unfold i; omega
    have time := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) le) (Nat.le_trans early late)
    have a := per i le q.1 (Nat.zero_le _)
    rw [(same i).2 _ (by omega), (same i).2 _ time] at a
    unfold Ld at a
    rwa [show lo - ((q.1 + P : Nat) : Int) + i = z - P by unfold i; omega,
         show lo - q.1 + i = z by unfold i; omega] at a
  · intro t ht
    rw [← (same (J+1)).2 _ (Nat.le_trans ht (Nat.le_add_right _ _)),
      ← (same (J+1)).2 _ ht, flip]

private theorem diag_step (q : Cell) :
    diag q - 1 ≤ diag (next x q) ∧ diag (next x q) ≤ diag q + 1 := by
  unfold diag next; split <;> simp only <;> omega

private theorem diag_eq {q : Cell} {P n : Nat} :
    diag (strike x q (n + 2 * P)) = diag (strike x q n) ↔
      strike x q (n + 2 * P) = ((strike x q n).1 + P, (strike x q n).2 - P) := by
  have := strike_level (x := x) q n
  have := strike_level (x := x) q (n + 2*P)
  unfold diag
  constructor
  · intro h; exact Prod.ext (by omega) (by omega)
  · intro h; rw [h]; simp only; omega

/-- In a finite strip the strike meets its own translate: the difference of the two diagonals is even,
moves by at most two, and cannot keep one sign for ever. -/
private theorem align {q : Cell} {lo hi : Int} {P : Nat}
    (bound : ∀ n, lo ≤ diag (strike x q n) ∧ diag (strike x q n) < hi) :
    ∃ n, diag (strike x q (n + 2*P)) = diag (strike x q n) := by
  apply Classical.byContradiction
  intro no
  let f := fun n => diag (strike x q n)
  have diff (n) : f (n+2*P) ≠ f n := fun h => no ⟨n,h⟩
  have step (n) : f n - 1 ≤ f (n+1) ∧ f (n+1) ≤ f n + 1 := diag_step (strike x q n)
  have parity (n) : f n = 2 * (strike x q n).1 - ((q.1 : Int) - q.2 + n) := by
    have := strike_level (x := x) q n
    unfold f diag; omega
  have same (n) : f (n+2*P) < f n ↔ f (0+2*P) < f 0 := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih =>
      rw [← ih, show n + 1 + 2 * P = n + 2 * P + 1 by omega]
      have d := diff (n+1)
      rw [show n + 1 + 2 * P = n + 2 * P + 1 by omega] at d
      have := diff n; have := step n; have := step (n+2*P)
      have := parity n; have := parity (n+2*P)
      omega
  have span (n) : lo ≤ f n ∧ f n < hi := bound n
  by_cases h : f (0+2*P) < f 0
  · have drop (k : Nat) : f (k*(2*P)) + k ≤ f 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul]
        have := (same (k*(2*P))).2 h
        omega
    have := drop (hi-lo).toNat; have := span 0; have := span ((hi-lo).toNat*(2*P)); omega
  · have rise (k : Nat) : f 0 + k ≤ f (k*(2*P)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul]
        have := mt (same (k*(2*P))).1 h
        have := diff (k*(2*P))
        omega
    have := rise (hi-lo).toNat; have := span 0; have := span ((hi-lo).toNat*(2*P)); omega

private theorem diag_ge {lo : Int} (left : ∀ z, z < lo → x z = false) {q : Cell} (b : Black x q) :
    lo ≤ diag q := by
  unfold diag
  apply Int.le_of_not_gt; intro low
  unfold Black at b
  rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega)] at b
  contradiction

private theorem follows_of_return {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) {P : Nat} (pos : 0 < P) (r : PrefixReturn x q P) :
    Follows x q P := by
  obtain ⟨J, _, _, _, cap, _⟩ := return_wall left root pos
  have bound (n) : lo ≤ diag (strike x q n) ∧ diag (strike x q n) < lo + J := by
    have a := strike_black b n
    exact ⟨diag_ge left a, cap _ a (return_along b r n)⟩
  obtain ⟨m, hm⟩ := align (P := P) bound
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact diag_eq.mp hm
  | succ k ih =>
    let n := m + k
    change strike x q (n + 1 + 2 * P) = ((strike x q (n+1)).1 + P, (strike x q (n+1)).2 - P)
    rw [show n + 1 + 2 * P = n + 2 * P + 1 by omega, strike, ih, strike]
    unfold next
    simp only
    rw [show (strike x q n).2 - P - 1 = (strike x q n).2 - 1 - P by omega,
        return_along b r n _ (by omega)]
    split
    · rfl
    · exact Prod.ext (Nat.add_right_comm _ _ _) rfl

/-- The black cells of a strike alone fix the cells to the left of its start: if the first `d` cells
after `q` are black again when moved `P` rows down and `P` cells west, so are the `d` cells to the
left of `q`, each in its own colour. -/
theorem recover_west {q : Cell} (b : Black x q) (P d : Nat)
    (copy : ∀ k, k ≤ d → Black x ((strike x q k).1 + P, (strike x q k).2 - P)) :
    ∀ z, q.2 - d ≤ z → z ≤ q.2 → evol x (q.1 + P) (z - P) = evol x q.1 z := by
  induction d generalizing q with
  | zero =>
    intro z low high
    rw [show z = q.2 by omega]
    exact (copy 0 (Nat.le_refl _)).trans b.symm
  | succ d ih =>
    intro z low high
    have now := ih b (fun k hk => copy k (by omega))
    by_cases near : q.2 - d ≤ z
    · exact now z near high
    have after := ih (next_black b) (fun k hk => by
      have a := copy (1+k) (by omega)
      rw [strike_add] at a
      exact a)
    unfold next at after
    split at after
    · exact after z (by simp only; omega) (by simp only; omega)
    · have down := after (z+1) (by simp only; omega) (by simp only; omega)
      simp only at down
      have here := now (z+1) (by omega) (by omega)
      have gate : (evol x (q.1+P) (z+1-P) || evol x (q.1+P) (z+1-P+1)) =
          (evol x q.1 (z+1) || evol x q.1 (z+1+1)) := by
        rw [here]
        by_cases e : z+1 = q.2
        · unfold Black at b
          rw [e, b]; rfl
        · rw [show z+1-P+1 = z+1+1-P by omega, now _ (by omega) (by omega)]
      have l := Rule30FiniteConfigs.evol_left x (q.1+P) (z+1-P)
      have r := Rule30FiniteConfigs.evol_left x q.1 (z+1)
      rw [show z+1-P-1 = z-P by omega, gate, show q.1+P+1 = q.1+1+P by omega, down] at l
      rw [show z+1-1 = z by omega] at r
      exact l.trans r.symm

/-- A finite test. Let the black tip `q` lie `j` diagonals east of the left edge. The prefix up to `q`
returns at lag `P` exactly when `q` and the next `j` cells of its strike are all black again `P` rows
down and `P` cells west. -/
theorem return_iff_black_copy {lo : Int} (left : ∀ z, z < lo → x z = false)
    {q : Cell} (b : Black x q) (P : Nat) :
    PrefixReturn x q P ↔ ∀ k, k ≤ (diag q - lo).toNat →
      Black x ((strike x q k).1 + P, (strike x q k).2 - P) := by
  constructor
  · intro h k _
    exact (return_along b h k _ (Int.le_refl _)).trans (strike_black b k)
  · intro h z hz
    by_cases s : z < lo - q.1
    · rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega),
        Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ s]
    · exact recover_west b P _ h z (by unfold diag; omega) hz

/-- The strike from a black cell repeats with period `P` exactly when the prefix up to one of its cells
returns at lag `P`. One return suffices, and at that very lag. -/
theorem follows_iff_return {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) {P : Nat} (pos : 0 < P) :
    Follows x q P ↔ ∃ n, PrefixReturn x (strike x q n) P := by
  constructor
  · rintro ⟨m, h⟩
    refine ⟨m, (return_iff_black_copy left (strike_black b m) P).2 ?_⟩
    intro k _
    rw [← strike_add, ← h _ (Nat.le_add_right _ _)]
    exact strike_black b _
  · rintro ⟨i, r⟩
    obtain ⟨m,h⟩ := follows_of_return left root (strike_black b i) pos r
    refine ⟨i+m, fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
    rw [Nat.add_assoc, strike_add, h k (by omega), ← strike_add]

/-- A strike and its tails have the same periods. -/
theorem follows_tail {q : Cell} (i P : Nat) :
    Follows x (strike x q i) P ↔ Follows x q P := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨i+m, fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
    rw [Nat.add_assoc, strike_add, h k (by omega), ← strike_add]
  · rintro ⟨m,h⟩
    refine ⟨m,fun n hn => ?_⟩
    rw [← strike_add, ← strike_add, ← Nat.add_assoc, h _ (by omega)]

/-- The periods of a strike are periods of its whole cluster. -/
theorem linked_follows {p q : Cell} (h : Linked (Black x) p q) (P : Nat) :
    Follows x p P ↔ Follows x q P := by
  obtain ⟨m, n, e⟩ := (linked_iff_meet h.head h.last).1 h
  rw [← follows_tail m P, e, follows_tail n P]

private theorem side {lo : Int} {J T : Nat} (white : ∀ t : Nat, T ≤ t → Ld x lo J t = false)
    {q : Cell} (b : Black x q) (late : T ≤ q.1) (n : Nat) :
    diag q < lo + J ↔ diag (strike x q n) < lo + J := by
  have := strike_side (W := fun t => lo + J - t) (T := T)
    (fun t ht => by rw [show lo + J - (t : Int) = lo - t + J by omega]; exact white t ht)
    (fun t _ => by omega) b late n
  unfold diag; omega

/-- For each `P > 0` one diagonal that has turned white separates the strikes with period `P` from all
others: from some row on, the strike from a black cell has period `P` exactly when the cell lies west
of it. This covers the strikes that start outside the settled part of the picture. -/
theorem period_cut {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {P : Nat} (pos : 0 < P) :
    ∃ J T : Nat, J ≤ 2^P * 2^P ∧ (∀ t : Nat, T ≤ t → Ld x lo J t = false) ∧
      ∀ q, Black x q → T ≤ q.1 → (Follows x q P ↔ diag q < lo + J) := by
  obtain ⟨J, T, cap, white, small, back, _⟩ := return_wall left root pos
  refine ⟨J, T, cap, white, fun q b late => ⟨fun f => ?_, fun h =>
    follows_of_return left root b pos (back q late (Int.le_of_lt h))⟩⟩
  obtain ⟨n, r⟩ := (follows_iff_return left root b pos).1 f
  exact (side white b late n).2 (small _ (strike_black b n) r)

/-! ### Confined strikes have a power of two as least period -/

private theorem confined_tail {q : Cell} (i : Nat) :
    Confined x (strike x q i) → Confined x q := by
  rintro ⟨B,b⟩
  refine ⟨max B (diag q + i),fun n => ?_⟩
  by_cases h : i ≤ n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [strike_add]; exact Int.le_trans (b k) (Int.le_max_left _ _)
  · have := strike_level (x := x) q n; have := strike_row (x := x) q n
    exact Int.le_trans (show diag (strike x q n) ≤ diag q + i by unfold diag; omega)
      (Int.le_max_right _ _)

private theorem reaches_age {lo : Int} (left : ∀ z, z < lo → x z = false) {q : Cell}
    (b : Black x q) (T : Nat) : ∃ n, T ≤ (strike x q n).1 := by
  let n := 2*T + q.2.natAbs + lo.natAbs
  have a := strike_black b n
  have h := strike_level (x := x) q n
  refine ⟨n, Nat.le_of_not_gt fun lt => ?_⟩
  unfold Black at a
  rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by unfold n at *; omega)] at a
  contradiction

private theorem old_prefix {lo : Int} (left : ∀ z, z < lo → x z = false) {q : Cell}
    {d : Nat} (depth : diag q ≤ lo + d) (age : 2^d - 1 ≤ q.1) :
    PrefixReturn x q (2^d) := by
  intro z hz
  by_cases outside : z < lo - q.1
  · rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega),
      Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ outside]
  let i := (z - lo + q.1).toNat
  have le : i ≤ d := by unfold i; unfold diag at depth; omega
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have a := period_mul (Rule30AgedLeftDiagonals.uniform_period (Ld_recurrence left) i)
    (2^(d-i)) q.1 (by omega)
  rw [← Nat.pow_add, Nat.sub_add_cancel le] at a
  unfold Ld at a
  rwa [show lo - ((q.1 + 2^d : Nat) : Int) + i = z - ↑(2^d : Nat) by unfold i; omega,
       show lo - q.1 + i = z by unfold i; omega] at a

private theorem follows_of_confined {lo : Int} (left : ∀ z, z < lo → x z = false)
    (root : x lo = true) {q : Cell} (b : Black x q) (bound : Confined x q) :
    ∃ e : Nat, Follows x q (2^e) := by
  obtain ⟨B, h⟩ := bound
  let d := (B-lo).toNat
  obtain ⟨n, hn⟩ := reaches_age left b (2^d - 1)
  exact ⟨d, (follows_iff_return left root b (Nat.two_pow_pos d)).2
    ⟨n, old_prefix left (by have := h n; unfold d; omega) hn⟩⟩

/-- A strike with a positive period is confined. -/
theorem confined_of_follows {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) {P : Nat} (pos : 0 < P) (f : Follows x q P) : Confined x q := by
  obtain ⟨n, r⟩ := (follows_iff_return left root b pos).1 f
  obtain ⟨J, _, _, _, cap, _⟩ := return_wall left root pos
  exact confined_tail n ⟨lo + J, fun k => Int.le_of_lt
    (cap _ (strike_black (strike_black b n) k) (return_along (strike_black b n) r k))⟩

private theorem follows_sub {q : Cell} {P Q : Nat} (hP : Follows x q P) (hQ : Follows x q Q)
    (le : P ≤ Q) : Follows x q (Q - P) := by
  obtain ⟨m, hm⟩ := hP
  obtain ⟨k, hk⟩ := hQ
  refine ⟨max m k, fun n hn => ?_⟩
  have a := hm (n + 2 * (Q - P)) (by omega)
  rw [show n + 2 * (Q - P) + 2 * P = n + 2 * Q by omega, hk n (by omega)] at a
  have u := congrArg Prod.fst a
  have v := congrArg Prod.snd a
  simp only at u v
  exact Prod.ext (by omega) (by omega)

/-- The periods of a strike that repeats are the multiples of the least one. -/
theorem periods_eq_multiples {q : Cell} {P : Nat} (pos : 0 < P) (f : Follows x q P) :
    ∃ p, 0 < p ∧ ∀ Q, Follows x q Q ↔ p ∣ Q := by
  classical
  induction P using Nat.strongRecOn with
  | ind P ih =>
    by_cases h : ∃ p, p < P ∧ 0 < p ∧ Follows x q p
    · obtain ⟨p, lt, pp, hp⟩ := h
      exact ih p lt pp hp
    refine ⟨P, pos, fun Q => ⟨fun g => ?_, ?_⟩⟩
    · induction Q using Nat.strongRecOn with
      | ind Q down =>
        by_cases le : P ≤ Q
        · have := down (Q - P) (by omega) (follows_sub f g le)
          exact (Nat.dvd_sub_iff_left le (Nat.dvd_refl P)).1 this
        · have : Q = 0 := Nat.eq_zero_of_not_pos fun h' => h ⟨Q, by omega, h', g⟩
          rw [this]; exact Nat.dvd_zero P
    · rintro ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := f
      refine ⟨m, fun n hn => ?_⟩
      induction k with
      | zero => simp
      | succ k ih' =>
        rw [Nat.mul_succ, show n + 2 * (P * k + P) = n + 2 * (P * k) + 2 * P by omega,
          hm _ (by omega), ih']
        exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- A strike of a row with a leftmost black cell is confined exactly when its periods are the
multiples of a power of two. -/
theorem confined_iff_dyadic {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) : Confined x q ↔ ∃ e : Nat, ∀ P, Follows x q P ↔ 2^e ∣ P := by
  constructor
  · intro h
    obtain ⟨d, f⟩ := follows_of_confined left root b h
    obtain ⟨p, _, all⟩ := periods_eq_multiples (Nat.two_pow_pos d) f
    obtain ⟨e, _, rfl⟩ := Rule30DiagonalRuns.dvd_two_pow d p ((all _).1 f)
    exact ⟨e, all⟩
  · rintro ⟨e, all⟩
    exact confined_of_follows left root b (Nat.two_pow_pos e) ((all _).2 (Nat.dvd_refl _))

/-- Take a row with leftmost black cell `lo`, and number its left diagonals from there. A strike is
confined exactly when it visits a cell of some diagonal `j` in row `2^j - 1` or later. So a strike
that is not confined stays east of a logarithmic curve at every step, and in the end it leaves every
diagonal behind. -/
theorem confined_iff_age {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) :
    Confined x q ↔ ∃ n, 2^(diag (strike x q n) - lo).toNat - 1 ≤ (strike x q n).1 := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨n,hn⟩ := reaches_age left b (2^(B-lo).toNat - 1)
    have a := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (diag (strike x q n) - lo).toNat ≤ (B-lo).toNat by have := h n; omega)
    exact ⟨n,Nat.le_trans (Nat.sub_le_sub_right a _) hn⟩
  · rintro ⟨n,h⟩
    exact confined_of_follows left root b (Nat.two_pow_pos _)
      ((follows_iff_return left root b (Nat.two_pow_pos _)).2 ⟨n, old_prefix left (by omega) h⟩)

private theorem double_without_single {lo : Int} (left : ∀ z, z < lo → x z = false)
    (root : x lo = true)
    {P : Nat} (pos : 0 < P) (N : Nat) :
    ∃ q : Cell, N ≤ q.1 ∧ Black x q ∧ Follows x q (2*P) ∧ ¬ Follows x q P := by
  obtain ⟨J,T,_,w,small,back,anti⟩ := return_wall left root pos
  obtain ⟨t,late,a⟩ : ∃ t, T+N ≤ t ∧ Ld x lo (J+1) t = true := by
    cases c : Ld x lo (J+1) (T+N) with
    | true => exact ⟨_,Nat.le_refl _,c⟩
    | false => exact ⟨T+N+P,by omega,by rw [anti _ (by omega), c]; rfl⟩
  let z := lo - t + ↑(J+1 : Nat)
  let q : Cell := (t,z)
  have b : Black x q := a
  have r : PrefixReturn x q (2*P) := by
    intro u hu
    change u ≤ z at hu
    change evol x (t+2*P) (u-↑(2*P : Nat)) = evol x t u
    by_cases e : u = z
    · have eq := anti (t+P) (by omega)
      rw [anti t (by omega), Bool.not_not] at eq
      unfold Ld at eq
      rw [e, show t+2*P = t+P+P by omega,
        show z-↑(2*P : Nat) = lo - ↑(t+P+P : Nat) + ↑(J+1 : Nat) by unfold z; omega]
      exact eq
    · have f := back (t,z-1) (by simp only; omega) (by simp only [diag]; unfold z; omega)
        u (by simp only; omega)
      have g := back (t+P,z-1-P) (by simp only; omega) (by simp only [diag]; unfold z; omega)
        (u-P) (by simp only; omega)
      simp only at f g
      rw [show t+2*P = t+P+P by omega, show u-↑(2*P : Nat) = u-P-P by omega,g,f]
  refine ⟨q, by simp only [q]; omega, b, follows_of_return left root b (by omega) r, ?_⟩
  intro f
  obtain ⟨n,h⟩ := (follows_iff_return left root b pos).1 f
  have west := (side w b (show T ≤ q.1 by simp only [q]; omega) n).2 (small _ (strike_black b n) h)
  simp only [diag,q,z] at west
  omega

/-- Every power of two occurs. A row with a leftmost black cell has, beyond any row `N`, a black cell in
whose cluster every strike has exactly the multiples of `2^e` as periods. In particular the row has
infinitely many clusters. -/
theorem every_dyadic_period {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    (e N : Nat) : ∃ q : Cell, N ≤ q.1 ∧ Black x q ∧
      ∀ p, Linked (Black x) q p → ∀ P, Follows x p P ↔ 2^e ∣ P := by
  suffices h : ∃ q : Cell, N ≤ q.1 ∧ Black x q ∧ ∀ P, Follows x q P ↔ 2^e ∣ P by
    obtain ⟨q, late, b, all⟩ := h
    exact ⟨q, late, b, fun p l P => (linked_follows l P).symm.trans (all P)⟩
  cases e with
  | zero =>
    have edge : ∀ t : Nat, Ld x lo 0 t = true := by
      intro t; induction t with
      | zero => simpa [Ld, evol] using root
      | succ t ih => exact ((Ld_recurrence left).1 t).trans ih
    obtain ⟨J, T, _, white, cut⟩ := period_cut left root Nat.one_pos
    have b : Black x (T + N, lo - ((T + N : Nat) : Int)) := by simpa [Ld, Black] using edge (T + N)
    have J0 : 0 < J := Nat.pos_of_ne_zero fun h => by
      have := white T (Nat.le_refl _); rw [h, edge] at this; contradiction
    obtain ⟨p, _, all⟩ := periods_eq_multiples Nat.one_pos
      ((cut _ b (Nat.le_add_right _ _)).2 (by simp only [diag]; omega))
    refine ⟨_, Nat.le_add_left _ _, b, fun P => (all P).trans ?_⟩
    rw [Nat.eq_one_of_dvd_one ((all 1).1 ((cut _ b (Nat.le_add_right _ _)).2
      (by simp only [diag]; omega)))]
  | succ e =>
    obtain ⟨q, late, b, two, one⟩ := double_without_single left root (Nat.two_pow_pos e) N
    rw [show 2 * 2^e = 2^(e+1) by rw [Nat.pow_succ, Nat.mul_comm]] at two
    obtain ⟨p, _, all⟩ := periods_eq_multiples (Nat.two_pow_pos _) two
    rcases Rule30RightPeriods.dvd_two_pow_succ ((all _).1 two) with rfl | h
    · exact ⟨q, late, b, all⟩
    · exact absurd ((all _).2 h) one

/-! ### Which strikes are confined? -/

/-- A strike that starts weakly above and weakly to the left of a confined one is confined. -/
theorem confined_of_le {p q : Cell} (row : p.1 ≤ q.1) (col : p.2 ≤ q.2)
    (h : Confined x q) : Confined x p := by
  let i := q.1 - p.1
  let j := (q.2 - p.2).toNat
  have a := strike_level (x := x) p i
  have c := strike_level (x := x) q j
  have r := strike_row (x := x) p i
  have s := strike_row (x := x) q j
  have eq : ((strike x p i).1 : Int) - (strike x p i).2 =
      (strike x q j).1 - (strike x q j).2 := by unfold i j at *; omega
  have le := strike_order (x := x) eq (by unfold i at *; omega)
  obtain ⟨B,b⟩ := h
  refine confined_tail i ⟨B,fun k => ?_⟩
  have u := le k
  have := strike_level (x := x) (strike x p i) k
  have := strike_level (x := x) (strike x q j) k
  have v := b (j+k)
  rw [strike_add] at v
  unfold diag at *
  omega

/-- A confined cluster has finitely many cells in each column. -/
theorem confined_leaves_column {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {p : Cell} (b : Black x p) (h : Confined x p) (c : Int) :
    ∃ T : Nat, ∀ t, T ≤ t → ¬Linked (Black x) p (t, c) := by
  obtain ⟨e, f⟩ := follows_of_confined left root b h
  obtain ⟨J, T, _, _, cut⟩ := period_cut left root (Nat.two_pow_pos e)
  refine ⟨T + (lo + J - c).toNat, fun t ht l => ?_⟩
  have := (cut _ l.last (by simp only; omega)).1 ((linked_follows l _).1 f)
  simp only [diag] at this
  omega

/-- Every strike of the row is confined exactly when infinitely many confined clusters meet the
column `c`: beyond any row `T` some black cell of the column has a confined strike and belongs to a
cluster that meets the column only in row `T` or later. So one strike that escapes makes every
late strike from every column escape. -/
theorem all_confined_iff_column {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    (c : Int) : (∀ p, Black x p → Confined x p) ↔
      ∀ T : Nat, ∃ t, T ≤ t ∧ Black x (t, c) ∧ Confined x (t, c) ∧
        ∀ s, s < T → ¬Linked (Black x) (s, c) (t, c) := by
  constructor
  · intro all T
    -- beyond row `U` none of the clusters met before row `T` has a cell in the column
    have gone : ∃ U, ∀ s, s < T → ∀ t, U ≤ t → ¬Linked (Black x) (s, c) (t, c) := by
      induction T with
      | zero => exact ⟨0, fun s h => absurd h (Nat.not_lt_zero s)⟩
      | succ T ih =>
        obtain ⟨U, hU⟩ := ih
        by_cases b : Black x (T, c)
        · obtain ⟨V, hV⟩ := confined_leaves_column left root b (all _ b) c
          refine ⟨max U V, fun s hs t ht => ?_⟩
          by_cases e : s = T
          · rw [e]; exact hV t (by omega)
          · exact hU s (by omega) t (by omega)
        · refine ⟨U, fun s hs t ht => ?_⟩
          by_cases e : s = T
          · rw [e]; exact fun l => b l.head
          · exact hU s (by omega) t ht
    obtain ⟨U, hU⟩ := gone
    apply Classical.byContradiction
    intro no
    refine Rule30FiniteConfigs.no_column_eventually_constant root left c
      ⟨max T U, false, fun t ht => ?_⟩
    cases e : evol x t c with
    | false => rfl
    | true => exact absurd ⟨t, by omega, e, all _ e, fun s hs => hU s hs t (by omega)⟩ no
  · intro cofinal p b
    obtain ⟨n, e⟩ := reaches_column left b (Int.min_le_left p.2 c)
    obtain ⟨t, ht, _, h, _⟩ := cofinal (strike x p n).1
    exact confined_tail n (confined_of_le ht (by simp only; omega) h)

/-- In one row the strikes with period `P` are those from a western part of the black cells. -/
theorem follows_west {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {P t : Nat} (pos : 0 < P) {u v : Int} (a : Black x (t,u)) (b : Black x (t,v))
    (uv : u ≤ v) (f : Follows x (t,v) P) : Follows x (t,u) P := by
  obtain ⟨J,T,_,_,cut⟩ := period_cut left root pos
  obtain ⟨n,late⟩ := reaches_age left a T
  let j := (v-u).toNat
  let q := strike x (t,v) j
  have l := strike_level (x := x) (t,v) j
  have r := strike_row (x := x) (t,v) j
  have same : ((t,u).1 : Int) - (t,u).2 = q.1 - q.2 := by
    simp only [q,j] at *; omega
  have le := strike_order (x := x) same (show (t,u).1 ≤ q.1 from r.1) n
  have bq : Black x q := strike_black b j
  have fq : Follows x q P := (follows_tail j _).2 f
  have east := (cut _ (strike_black bq n) (Nat.le_trans late le)).1 ((follows_tail n _).2 fq)
  refine (follows_tail n _).1 ((cut _ (strike_black a n) late).2 ?_)
  have := strike_level (x := x) (t,u) n
  have := strike_level (x := x) q n
  unfold diag at *
  omega

/-- A strike enters the next row at the rightmost black cell weakly to the left of its start. -/
theorem next_row_max {lo : Int} (left : ∀ z, z < lo → x z = false)
    {t : Nat} {z : Int} (b : Black x (t,z)) :
    ∃ n y, strike x (t,z) n = (t+1,y) ∧ y ≤ z ∧
      ∀ u, u ≤ z → Black x (t+1,u) → u ≤ y := by
  have search (k : Nat) : ∀ z : Int, z - k < lo - t → Black x (t,z) →
      ∃ n y, strike x (t,z) n = (t+1,y) ∧ y ≤ z ∧
        ∀ u, u ≤ z → Black x (t+1,u) → u ≤ y := by
    induction k with
    | zero =>
      intro v lt a
      unfold Black at a
      simp only at a
      rw [Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega)] at a
      contradiction
    | succ k ih =>
      intro v lt a
      cases c : evol x t (v-1) with
      | false => exact ⟨1,v,by simp [strike,next,c],Int.le_refl _,fun _ h _ => h⟩
      | true =>
        obtain ⟨n,y,g,h,m⟩ := ih (v-1) (by omega) c
        refine ⟨1+n,y,?_,by omega,fun u le hu => m u ?_ hu⟩
        · rw [strike_add, show strike x (t,v) 1 = (t,v-1) by simp [strike,next,c]]
          exact g
        · by_cases e : u = v
          · change evol x (t+1) u = true at hu
            rw [e,below_black a,c] at hu
            contradiction
          · omega
  exact search (z-lo+t+1).toNat z (by omega) b

/-- One row decides the row before. For `P > 0` the strike from the black cell `(t, z)` has period `P`
exactly when the strikes from all black cells of row `t + 1` at or left of column `z` have it. So the
first failure of row `t` is the first black cell at or right of the first failure of row `t + 1`. -/
theorem follows_iff_next_row {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {t P : Nat} (pos : 0 < P) {z : Int} (b : Black x (t,z)) :
    Follows x (t,z) P ↔ ∀ u, u ≤ z → Black x (t+1,u) → Follows x (t+1,u) P := by
  obtain ⟨n,y,e,le,m⟩ := next_row_max left b
  have byy := strike_black b n
  have eq := follows_tail (x := x) (q := (t,z)) n P
  rw [e] at byy eq
  exact ⟨fun f u h a => follows_west left root pos a byy (m u h a) (eq.2 f),
         fun ok => eq.1 (ok y le byy)⟩

/-! ### The single seed -/

open Rule30Realization (seed evol_seed)

/-- The single seed is white to the left of its black cell. -/
theorem seed_left : ∀ z : Int, z < 0 → seed z = false := by
  intro z hz; simp only [seed, decide_eq_false_iff_not]; omega

/-- The right edge of the seed's picture is black. -/
theorem edge_black (t : Nat) : Black seed (t,t) := by
  unfold Black; simp only [evol_seed]
  simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero t

/-- For each `P > 0` the strikes with period `P` from the right edge of the seed's picture are the first
`E` ones, for some number `E`. -/
theorem edge_cut {P : Nat} (pos : 0 < P) :
    ∃ E : Nat, ∀ t : Nat, Follows seed (t,t) P ↔ t < E := by
  have early (t : Nat) (f : Follows seed (t+1,↑(t+1 : Nat)) P) : Follows seed (t,t) P := by
    apply (follows_iff_next_row seed_left (by decide) pos (edge_black t)).2
    intro u h b
    exact follows_west seed_left (by decide) pos b (edge_black (t+1)) (by omega) f
  have mono (n m : Nat) (le : n ≤ m) (h : Follows seed (m,m) P) : Follows seed (n,n) P := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction k with
    | zero => exact h
    | succ k ih => exact ih (early (n+k) h)
  obtain ⟨J,T,_,_,cut⟩ := period_cut seed_left (by decide) pos
  have fail : ¬ Follows seed (T+J,↑(T+J : Nat)) P := by
    intro h
    have w := (cut _ (edge_black (T+J)) (Nat.le_add_right _ _)).1 h
    simp only [diag] at w; omega
  have first (k : Nat) (hk : ¬ Follows seed (k,k) P) :
      ∃ E : Nat, ∀ t : Nat, Follows seed (t,t) P ↔ t < E := by
    induction k with
    | zero =>
      exact ⟨0,fun t => ⟨fun h => absurd (mono 0 t (Nat.zero_le _) h) hk,fun h => by omega⟩⟩
    | succ k ih =>
      by_cases ok : Follows seed (k,k) P
      · refine ⟨k+1,fun t => ⟨fun h => ?_,fun h => mono t k (by omega) ok⟩⟩
        exact Nat.lt_of_not_ge (fun le => hk (mono _ _ le h))
      · exact ih ok
  exact first _ fail

/-- Every strike of the single seed is confined exactly when the numbers `E` of `edge_cut` for the
powers of two are unbounded. -/
theorem seed_confined_iff_cuts {E : Nat → Nat}
    (cuts : ∀ k t : Nat, Follows seed (t,t) (2^k) ↔ t < E k) :
    (∀ p, Black seed p → Confined seed p) ↔ ∀ N : Nat, ∃ k, N < E k := by
  constructor
  · intro h N
    obtain ⟨k, f⟩ := follows_of_confined seed_left (by decide) (edge_black N) (h _ (edge_black N))
    exact ⟨k, (cuts k N).1 f⟩
  · intro large p _
    obtain ⟨k, hk⟩ := large (p.1 + p.2.natAbs)
    exact confined_of_le (by simp only; omega) (by simp only; omega)
      (confined_of_follows seed_left (by decide) (edge_black _) (Nat.two_pow_pos k)
        ((cuts k _).2 hk))

end Ruliology.CellularAutomata.Rule30StrikePeriods
