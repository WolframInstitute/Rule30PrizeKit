module

public import Ruliology.CellularAutomata.Rule30Settling
public import Ruliology.CellularAutomata.Rule30SuperluminalWaves

/-!
# When two columns of a rule 30 history repeat

Jen showed that beside white at most one column of a finite row repeats (`Rule30Jen`). Here the starting
row is any row of the whole line, and a column repeats if it does so from some tick on.

* `repeating_columns`: the repeating columns are none, a single one, all up to some column, or all.
* `two_repeat_iff`: two columns repeat exactly when, from some tick on, a western half-line of the
  history is the history of a spatially periodic row.
* `background_iff`: if the row is a spatially periodic row `e` far to the west, two columns repeat
  exactly when a western half-line of the history becomes and stays that of `e` at the same ticks.

The proof goes as follows. Two repeating columns make every column between them repeat
(`Rule30FiniteConfigs.between_periodic`), and two neighbours with a common period hand it to every
column west of them, because a cell is fixed by the two columns east of it. Among these columns two
neighbouring pairs are equal, so the half-line repeats in space as well. Its row at the onset extends to
a periodic row of the whole line (`Rule30Settling.repeatWest`), and the half-line cannot tell the two
apart. Two periodic rows that agree on a half-line are equal (`Rule30Settling.periodic_unique`), which
names the row.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoColumns

open Rule30Jen Rule30Realization Rule30Settling
open Rule30InverseSpatialPeriod (Period)
open Rule30ZeroBoundaryBarriers (evol_restart)
open Rule30PeriodicPreimageDepth (shift_nat modulo_read)

/-- Column `i` of the history of `y` repeats from some tick on. -/
def Repeats (y : Row) (i : Int) : Prop := EventuallyPeriodic fun t => evol y t i

/-- Two columns of the history of `y` repeat, each with its own period. -/
def TwoRepeat (y : Row) : Prop := ∃ i j, i ≠ j ∧ Repeats y i ∧ Repeats y j

variable {y e : Row}

/-- Two repeating columns give a western half-line of columns with one period and one onset. -/
private theorem TwoRepeat.half (h : TwoRepeat y) :
    ∃ c T P, 0 < P ∧ ∀ i, i ≤ c → ∀ t, T ≤ t → evol y (t + P) i = evol y t i := by
  have main {i j : Int} (lt : i < j) (a : Repeats y i) (b : Repeats y j) :
      ∃ c T P, 0 < P ∧ ∀ i, i ≤ c → ∀ t, T ≤ t → evol y (t + P) i = evol y t i := by
    have n : Repeats y (i + 1) := by
      by_cases e : j = i + 1
      · rwa [← e]
      · exact Rule30FiniteConfigs.between_periodic (by omega) a b
    obtain ⟨T, P, pos, u, v⟩ := common_period a n
    refine ⟨i, T, P, pos, fun k hk => ?_⟩
    have := (Rule30FiniteConfigs.periodic_left_all u v (i - k).toNat).1
    rwa [show i - ((i - k).toNat : Int) = k by omega] at this
  obtain ⟨i, j, ne, a, b⟩ := h
  rcases Int.lt_or_gt_of_ne ne with lt | lt
  · exact main lt a b
  · exact main lt b a

/-- If two columns repeat, then every column west of a repeating one repeats. -/
private theorem TwoRepeat.west (h : TwoRepeat y) {j : Int} (hj : Repeats y j) :
    ∀ i, i ≤ j → Repeats y i := by
  obtain ⟨c, T, P, pos, per⟩ := h.half
  have up : ∀ n : Nat, c + n ≤ j → Repeats y (c + n) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨T, P, pos, per _ (by omega)⟩
    | succ n ih =>
      intro hn
      rw [Int.natCast_succ, ← Int.add_assoc]
      by_cases e : c + n + 1 = j
      · rwa [e]
      · exact Rule30FiniteConfigs.between_periodic (k := j) (by omega) (ih (by omega)) hj
  intro i hi
  by_cases le : i ≤ c
  · exact ⟨T, P, pos, per i le⟩
  · have := up (i - c).toNat (by omega)
    rwa [show c + ((i - c).toNat : Int) = i by omega] at this

/-- The repeating columns of a history are none, a single one, all up to some column, or all. -/
theorem repeating_columns (y : Row) :
    (∀ i, ¬ Repeats y i) ∨ (∃ c, ∀ i, Repeats y i ↔ i = c) ∨ (∃ c, ∀ i, Repeats y i ↔ i ≤ c) ∨
      ∀ i, Repeats y i := by
  by_cases none : ∀ i, ¬ Repeats y i
  · exact Or.inl none
  obtain ⟨c, hc⟩ := Classical.not_forall_not.mp none
  refine Or.inr ?_
  by_cases two : TwoRepeat y
  · refine Or.inr ?_
    by_cases all : ∀ i, Repeats y i
    · exact Or.inr all
    obtain ⟨m, hm⟩ := Classical.not_forall.mp all
    have last : ∀ n : Nat, ¬ Repeats y (c + n) → ∃ k, ∀ i, Repeats y i ↔ i ≤ k := by
      intro n
      induction n with
      | zero => intro h; exact absurd (by simpa using hc) h
      | succ n ih =>
        intro h
        by_cases q : Repeats y (c + n)
        · exact ⟨c + n, fun i =>
            ⟨fun r => Classical.byContradiction fun lt => h (two.west r _ (by omega)),
            fun le => two.west q i le⟩⟩
        · exact ih q
    have gt : c < m := Classical.byContradiction fun le => hm (two.west hc m (by omega))
    exact Or.inl (last (m - c).toNat (by rwa [show c + ((m - c).toNat : Int) = m by omega]))
  · exact Or.inl ⟨c, fun i => ⟨fun r => Classical.byContradiction fun ne => two ⟨i, c, ne, r, hc⟩,
      fun e => e ▸ hc⟩⟩

/-- Two neighbouring columns equal to two others from some tick on: so are all columns west of them. -/
private theorem same_west {s n : Int} {T : Nat} (a : ∀ t, T ≤ t → evol y t s = evol y t (s - n))
    (b : ∀ t, T ≤ t → evol y t (s - 1) = evol y t (s - n - 1)) (k : Nat) :
    ∀ t, T ≤ t → evol y t (s - k) = evol y t (s - k - n) ∧
      evol y t (s - k - 1) = evol y t (s - k - n - 1) := by
  induction k with
  | zero => intro t ht; simpa using ⟨a t ht, b t ht⟩
  | succ k ih =>
    intro t ht
    have u := ih t ht
    have v := ih (t + 1) (by omega)
    rw [show s - ((k + 1 : Nat) : Int) = s - k - 1 by omega,
      show s - k - 1 - n = s - k - n - 1 by omega]
    refine ⟨u.2, ?_⟩
    rw [Rule30FiniteConfigs.evol_left y t (s - k - 1),
      Rule30FiniteConfigs.evol_left y t (s - k - n - 1), v.2, u.2,
      show s - k - 1 + 1 = s - (k : Int) by omega, show s - k - n - 1 + 1 = s - k - n by omega, u.1]

/-- A half-line of repeating columns repeats in space as well. -/
private theorem half_space {c : Int} {T P : Nat} (pos : 0 < P)
    (h : ∀ i, i ≤ c → ∀ t, T ≤ t → evol y (t + P) i = evol y t i) :
    ∃ (d : Int) (n : Nat), d ≤ c ∧ 0 < n ∧ ∀ i, i ≤ d → ∀ t, T ≤ t → evol y t (i - n) = evol y t i := by
  let word (m : Nat) : List Bool :=
    (List.range (2 * P)).map fun r : Nat => evol y (T + r / 2) (c - m - ((r % 2 : Nat) : Int))
  obtain ⟨m, n, lt, _, e⟩ := pigeonhole (2 * P) word (by intro m; simp [word])
  have read (r : Nat) (hr : r < 2 * P) : evol y (T + r / 2) (c - m - ((r % 2 : Nat) : Int)) =
      evol y (T + r / 2) (c - n - ((r % 2 : Nat) : Int)) := by
    have := congrArg (fun l => l.getD r false) e
    simpa [word, List.getD_eq_getElem?_getD, hr] using this
  have all (t : Nat) (ht : T ≤ t) :
      evol y t (c - m) = evol y t (c - n) ∧ evol y t (c - m - 1) = evol y t (c - n - 1) := by
    obtain ⟨s, hs⟩ : ∃ s, s = (t - T) % P := ⟨_, rfl⟩
    have lt : s < P := hs ▸ Nat.mod_lt _ pos
    have move (i : Int) (hi : i ≤ c) : evol y t i = evol y (T + s) i := by
      have w : t = T + s + (t - T) / P * P := by
        have := Nat.mod_add_div (t - T) P
        rw [Nat.mul_comm, ← hs] at this; omega
      conv => lhs; rw [w]
      exact periodic_mul (f := fun t => evol y t i) (h i hi) _ _ (by omega)
    have a := read (2 * s) (by omega)
    have b := read (2 * s + 1) (by omega)
    rw [show 2 * s / 2 = s by omega, show 2 * s % 2 = 0 by omega] at a
    rw [show (2 * s + 1) / 2 = s by omega, show (2 * s + 1) % 2 = 1 by omega] at b
    rw [move _ (by omega), move _ (by omega), move _ (by omega), move _ (by omega)]
    exact ⟨by simpa using a, by simpa using b⟩
  refine ⟨c - m, n - m, by omega, by omega, fun i hi t ht => ?_⟩
  have := (same_west (y := y) (s := c - m) (n := ((n - m : Nat) : Int)) (T := T)
    (fun t ht => by
      rw [show c - (m : Int) - ((n - m : Nat) : Int) = c - n by omega]; exact (all t ht).1)
    (fun t ht => by
      rw [show c - (m : Int) - ((n - m : Nat) : Int) = c - n by omega]; exact (all t ht).2)
    (c - m - i).toNat t ht).1
  rw [show c - (m : Int) - ((c - m - i).toNat : Int) = i by omega] at this
  exact this.symm

/-- Every later row of a spatially periodic row has the same spatial period. This is
`Rule30SuperluminalWaves.evol_periodic` for one period. -/
theorem later_period {n : Nat} (per : Period e n) (t : Nat) : Period (evol e t) n := fun i => by
  simpa using Rule30SuperluminalWaves.evol_periodic per 1 t i

/-- The rows of a spatially periodic row repeat in time. -/
theorem periodic_in_time {n : Nat} (pos : 0 < n) (per : Period e n) :
    ∃ T P, 0 < P ∧ ∀ t, T ≤ t → evol e (t + P) = evol e t := by
  obtain ⟨a, b, lt, _, eq⟩ := pigeonhole n (fun t => (List.range n).map fun r : Nat => evol e t r)
    (by intro; simp)
  have same : evol e b = evol e a := by
    funext i
    have lo := Int.emod_nonneg i (show (n : Int) ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos i (show (0 : Int) < n by omega)
    have := congrArg (fun l => l.getD (i % n).toNat false) eq
    rw [modulo_read (later_period per b) i, modulo_read (later_period per a) i,
      ← Int.toNat_of_nonneg lo]
    simpa [List.getD_eq_getElem?_getD, show (i % n).toNat < n by omega] using this.symm
  refine ⟨a, b - a, by omega, fun t ht => funext fun i => ?_⟩
  have u := evol_restart e b (t - a) i
  rw [show b + (t - a) = t + (b - a) by omega] at u
  have v := evol_restart e a (t - a) i
  rw [show a + (t - a) = t by omega] at v
  rw [← u, ← v]
  exact congrFun (congrFun (congrArg evol same) (t - a)) i

/-- Two columns of a history repeat exactly when, from some tick on, a western half-line of it is the
history of a spatially periodic row. -/
theorem two_repeat_iff : TwoRepeat y ↔ ∃ (e : Row) (n : Nat) (c : Int) (S : Nat), 0 < n ∧ Period e n ∧
    ∀ t i, i ≤ c → evol y (S + t) i = evol e t i := by
  constructor
  · intro h
    obtain ⟨c0, T, P, pos, per⟩ := h.half
    obtain ⟨c, n, le, hn, space⟩ := half_space pos per
    have pe := repeat_period (evol y T) c n
    have agree : Agrees (evol y T) (repeatWest (evol y T) c n) c := repeat_agrees hn fun i hi => by
      have := space (i + n) hi T (Nat.le_refl _)
      rwa [Int.add_sub_cancel, eq_comm] at this
    refine ⟨_, n, c, T, hn, pe, fun t i hi => ?_⟩
    have far : i - ((t * n : Nat) : Int) ≤ c - t := by
      have := Nat.le_mul_of_pos_right t hn
      omega
    have a := Rule30SuperluminalWaves.evol_periodic pe t t (i - ((t * n : Nat) : Int))
    rw [show i - ((t * n : Nat) : Int) + (t : Int) * n = i by push_cast; omega] at a
    have b := same_left agree t _ far
    have back := shift_nat (f := fun q => evol y (T + t) (-q)) (lo := -c) (p := n)
      (fun q hq => by
        show evol y (T + t) (-(q + n)) = evol y (T + t) (-q)
        rw [show -(q + (n : Int)) = -q - n by omega]
        exact space _ (by omega) _ (by omega)) t (-i) (by omega)
    have back : evol y (T + t) (-(-i + ((t * n : Nat) : Int))) = evol y (T + t) (- -i) := back
    rw [Int.neg_neg, show -(-i + ((t * n : Nat) : Int)) = i - ((t * n : Nat) : Int) by omega] at back
    rw [a, ← b, ← back]
    exact (evol_restart y T t _).symm
  · rintro ⟨e, n, c, S, hn, he, h⟩
    obtain ⟨T, P, pos, per⟩ := periodic_in_time hn he
    have one (i : Int) (hi : i ≤ c) : Repeats y i := by
      refine ⟨S + T, P, pos, fun t ht => ?_⟩
      show evol y (t + P) i = evol y t i
      rw [show t + P = S + (t - S + P) by omega, h _ i hi, per _ (by omega), ← h _ i hi,
        show S + (t - S) = t by omega]
    exact ⟨c, c - 1, by omega, one c (by omega), one _ (by omega)⟩

/-- Let a row be a spatially periodic row `e` far to the west. Two columns of its history repeat exactly
when, from some tick on, a western half-line of it is the history of `e`. -/
theorem background_iff {n : Nat} (pos : 0 < n) (per : ∀ i, e (i + n) = e i) {b : Int}
    (west : ∀ i, i ≤ b → y i = e i) :
    TwoRepeat y ↔ ∃ (c : Int) (S : Nat), ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = evol e t i := by
  rw [two_repeat_iff]
  constructor
  · rintro ⟨f, m, c, S, hm, pf, h⟩
    have eq : f = evol e S :=
      periodic_unique (r := min c (b - S)) hm pos pf (later_period per S) fun i hi => by
      rw [← same_left west S i (by omega)]
      exact (h 0 i (by omega)).symm
    refine ⟨c, S, fun t ht i hi => ?_⟩
    rw [show t = S + (t - S) by omega, h _ i hi, eq]
    exact evol_restart e S (t - S) i
  · rintro ⟨c, S, h⟩
    refine ⟨evol e S, n, c, S, pos, later_period per S, fun t i hi => ?_⟩
    rw [h _ (by omega) i hi]
    exact (evol_restart e S t i).symm

end Ruliology.CellularAutomata.Rule30TwoColumns
