module

public import Ruliology.CellularAutomata.Rule30PeriodThreeBackwardPreimage

/-!
# Rule 30: what Jen's theorem cannot show about random right halves

A row has white cells far on the left, a fixed finite left part, and a fair coin for every cell to the right. For Rule 30 it is open
whether a given column of such a row is eventually periodic with probability `0`. This module shows that the facts used so far cannot
settle it. They hold for Rule 210, `left xor (not center and right)` (`Rule30Realization.g210`), and there the probability is not `0`.

* `one_column`: for every rule `left xor g (center, right)` with `g 0 0 = 0`, `g 0 1 = 1` (Rules 30, 90, 150, 210, ...) and every row with
  a leftmost black cell at most one column is eventually periodic. `masked` is the masked form.
* `hidden`: under Rule 210 let the leftmost black cell be at `0` and let the next one, if there is one, come after an even number of white
  cells. Then at tick `t` all cells at or left of `t` are those of the single black cell. The rest of the row is never seen there.
* `center_white`: so column `0` is white from tick `1` on. `black_black` is the case of a black cell at `1`, which is half of all rows: column
  `0` is eventually periodic for every one of them, and column `1` shows the same for all of them and is not eventually periodic.

**What this means for Rule 30.** Fix a word `w` and ask for the rows whose column `0` repeats it. What column `1` shows at the white ticks is then
the same for all these rows, and by Jen's theorem it is not eventually periodic. One would like to conclude that only few right halves show
this one sequence. Rule 210 has the same left edge, the same one-column theorem, and also sees column `1` exactly at the white ticks, but
there half of all right halves show one sequence. So a proof for Rule 30 has to use the OR.

**How it works.** The cell `t` at tick `t` is black for ever, and a black center cell makes Rule 210 ignore its right neighbor. Under Rule 30
a black center cell does this too, but no such cell can move to the right with speed one unless the rest is white (`or_front`).

**What this does not show.** The shares are not formalized; the theorems are about single rows. It does not say that the probability is positive for Rule 30.

**Related work.** `Rule30Realization.barrier` has the same message for the single black cell, `Rule30FiniteConfigs` has `one_column` for Rule 30.
The argument for `one_column` is due to E. Jen: *Aperiodicity in one-dimensional cellular automata*, Los Alamos report LA-UR-90-761 (1990),
where Rule 210 is on the list.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Rule210Coins
open Rule30Jen Rule30Realization
open Rule30PeriodThreeBackwardPreimage (evolG)

/-! ### At most one column repeats, for every rule of this form -/

section general
variable {g : Bool → Bool → Bool} {x : Int → Bool} {lo : Int}

theorem white_left (g00 : g false false = false) (zero : ∀ p, p < lo → x p = false) :
    ∀ (t : Nat) (p : Int), p < lo - t → evolG g x t p = false
  | 0, p, h => zero p (by omega)
  | t + 1, p, h => by
    show xor (evolG g x t (p - 1)) (g (evolG g x t p) (evolG g x t (p + 1))) = false
    rw [white_left g00 zero t (p - 1) (by omega), white_left g00 zero t p (by omega), white_left g00 zero t (p + 1) (by omega), g00]
    rfl

theorem left_edge (g00 : g false false = false) (g01 : g false true = true) (one : x lo = true) (zero : ∀ p, p < lo → x p = false) :
    ∀ t : Nat, evolG g x t (lo - t) = true
  | 0 => by simpa [evolG] using one
  | t + 1 => by
    show xor (evolG g x t (lo - ((t + 1 : Nat) : Int) - 1)) (g (evolG g x t (lo - ((t + 1 : Nat) : Int)))
      (evolG g x t (lo - ((t + 1 : Nat) : Int) + 1))) = true
    rw [white_left g00 zero t _ (by omega), white_left g00 zero t _ (by omega),
      show lo - ((t + 1 : Nat) : Int) + 1 = lo - (t : Int) by omega, left_edge g00 g01 one zero t, g01]
    rfl

theorem solve_left (t : Nat) (i : Int) : evolG g x t (i - 1) = xor (evolG g x (t + 1) i) (g (evolG g x t i) (evolG g x t (i + 1))) := by
  show evolG g x t (i - 1) = xor (xor (evolG g x t (i - 1)) (g (evolG g x t i) (evolG g x t (i + 1))))
    (g (evolG g x t i) (evolG g x t (i + 1)))
  cases evolG g x t (i - 1) <;> cases g (evolG g x t i) (evolG g x t (i + 1)) <;> rfl

/-- Two neighboring columns do not both repeat. -/
theorem not_neighbors (g00 : g false false = false) (g01 : g false true = true) (one : x lo = true) (zero : ∀ p, p < lo → x p = false)
    (i : Int) (h0 : EventuallyPeriodic fun t => evolG g x t i) (h1 : EventuallyPeriodic fun t => evolG g x t (i + 1)) : False := by
  obtain ⟨T, P, hP, h0, h1⟩ := common_period h0 h1
  have all : ∀ m : Nat, (∀ t, T ≤ t → evolG g x (t + P) (i - m) = evolG g x t (i - m)) ∧
      ∀ t, T ≤ t → evolG g x (t + P) (i - m + 1) = evolG g x t (i - m + 1) := by
    intro m
    induction m with
    | zero => simpa using ⟨h0, h1⟩
    | succ m ih =>
      refine ⟨fun t ht => ?_, ?_⟩
      · have e : i - ((m + 1 : Nat) : Int) = i - (m : Int) - 1 := by omega
        rw [e, solve_left, solve_left t, show t + P + 1 = (t + 1) + P by omega, ih.1 (t + 1) (by omega), ih.1 t ht, ih.2 t ht]
      · rw [show i - ((m + 1 : Nat) : Int) + 1 = i - (m : Int) by omega]
        exact ih.1
  obtain ⟨m, hm⟩ : ∃ m : Nat, i - lo + T + P + 1 ≤ m := ⟨(i - lo + T + P + 1).toNat, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t : Nat, (t : Int) = lo - (i - m) := ⟨(lo - (i - m)).toNat, by omega⟩
  have per := (all m).1 (t - P) (by omega)
  have edge := left_edge g00 g01 one zero t
  rw [show lo - (t : Int) = i - m by omega] at edge
  rw [show t - P + P = t by omega, edge, white_left g00 zero (t - P) _ (by omega)] at per
  exact absurd per (by decide)

/-- The masked form of Jen's theorem for every rule of this form: beside a repeating column the values `g (center, right)` do not repeat.
For Rules 30 and 210 they show the right neighbor exactly at the white ticks. -/
theorem masked (g00 : g false false = false) (g01 : g false true = true) (one : x lo = true) (zero : ∀ p, p < lo → x p = false)
    {i : Int} (h : EventuallyPeriodic fun t => evolG g x t i) :
    ¬ EventuallyPeriodic fun t => g (evolG g x t i) (evolG g x t (i + 1)) := by
  intro h'
  obtain ⟨T, P, hP, per, per'⟩ := common_period h h'
  refine not_neighbors g00 g01 one zero (i - 1) ⟨T, P, hP, fun t ht => ?_⟩ (by rwa [show i - 1 + 1 = i by omega])
  show evolG g x (t + P) (i - 1) = evolG g x t (i - 1)
  have a : evolG g x (t + P + 1) i = evolG g x (t + 1) i := by
    rw [show t + P + 1 = t + 1 + P by omega]; exact per (t + 1) (by omega)
  rw [solve_left, solve_left t, a]
  exact congrArg _ (per' t ht)

/-- The cells strictly between the columns `j` and `k` at tick `t`. -/
def strip (g : Bool → Bool → Bool) (x : Int → Bool) (j k : Int) (t : Nat) : List Bool :=
  (List.range (k - j - 1).toNat).map fun r : Nat => evolG g x t (j + 1 + r)

theorem strip_agree {j k : Int} {a b : Nat} (hs : strip g x j k a = strip g x j k b)
    (hb : ∀ r, evolG g x (a + r) j = evolG g x (b + r) j ∧ evolG g x (a + r) k = evolG g x (b + r) k) :
    ∀ r i, j ≤ i → i ≤ k → evolG g x (a + r) i = evolG g x (b + r) i := by
  intro r
  induction r with
  | zero =>
    intro i h1 h2
    by_cases e1 : i = j
    · rw [e1]; exact (hb 0).1
    by_cases e2 : i = k
    · rw [e2]; exact (hb 0).2
    have := List.map_inj_left.1 hs (i - j - 1).toNat (List.mem_range.2 (by omega))
    rwa [show j + 1 + (((i - j - 1).toNat : Nat) : Int) = i by omega] at this
  | succ r ih =>
    intro i h1 h2
    by_cases e1 : i = j
    · rw [e1]; exact (hb (r + 1)).1
    by_cases e2 : i = k
    · rw [e2]; exact (hb (r + 1)).2
    show xor (evolG g x (a + r) (i - 1)) (g (evolG g x (a + r) i) (evolG g x (a + r) (i + 1))) =
      xor (evolG g x (b + r) (i - 1)) (g (evolG g x (b + r) i) (evolG g x (b + r) (i + 1)))
    rw [ih (i - 1) (by omega) (by omega), ih i (by omega) (by omega), ih (i + 1) (by omega) (by omega)]

/-- Right of a repeating column and left of another one the next column repeats too. -/
theorem between {j k : Int} (hjk : j + 1 < k) (hj : EventuallyPeriodic fun t => evolG g x t j)
    (hk : EventuallyPeriodic fun t => evolG g x t k) : EventuallyPeriodic fun t => evolG g x t (j + 1) := by
  obtain ⟨T, P, hP, hpj, hpk⟩ := common_period hj hk
  obtain ⟨m, n, hmn, -, he⟩ := pigeonhole (k - j - 1).toNat (fun m => strip g x j k (T + m * P))
    (fun m => by simp only [strip, List.length_map, List.length_range])
  have le : m * P ≤ n * P := Nat.mul_le_mul_right _ (by omega)
  have sub : (n - m) * P = n * P - m * P := Nat.sub_mul ..
  refine ⟨T + m * P, (n - m) * P, Nat.mul_pos (by omega) hP, fun t ht => ?_⟩
  have key := strip_agree he (fun r => ⟨?_, ?_⟩) (t - (T + m * P)) (j + 1) (by omega) (by omega)
  · rw [show T + m * P + (t - (T + m * P)) = t by omega, show T + n * P + (t - (T + m * P)) = t + (n - m) * P by omega] at key
    exact key.symm
  · rw [show T + n * P + r = (T + m * P + r) + (n - m) * P by omega]
    exact (periodic_mul (f := fun t => evolG g x t j) hpj (n - m) _ (by omega)).symm
  · rw [show T + n * P + r = (T + m * P + r) + (n - m) * P by omega]
    exact (periodic_mul (f := fun t => evolG g x t k) hpk (n - m) _ (by omega)).symm

/-- **At most one column repeats**, for every rule `left xor g (center, right)` with `g 0 0 = 0` and `g 0 1 = 1` and every row with a
leftmost black cell. -/
theorem one_column (g00 : g false false = false) (g01 : g false true = true) (one : x lo = true) (zero : ∀ p, p < lo → x p = false)
    {j k : Int} (hj : EventuallyPeriodic fun t => evolG g x t j) (hk : EventuallyPeriodic fun t => evolG g x t k) : j = k := by
  have lt : ∀ a b : Int, a < b → (EventuallyPeriodic fun t => evolG g x t a) → (EventuallyPeriodic fun t => evolG g x t b) → False := by
    intro a b h ha hb
    by_cases e : b = a + 1
    · subst e; exact not_neighbors g00 g01 one zero a ha hb
    · exact not_neighbors g00 g01 one zero a ha (between (by omega) ha hb)
  exact Classical.byContradiction fun ne => (Int.lt_or_gt_of_ne ne).elim (lt j k · hj hk) (lt k j · hk hj)

end general

/-! ### Rule 210 -/

/-- The first black cell of `y 0, y 1, ...`, if there is one, comes after an even number of white cells. -/
def EvenGap (y : Nat → Bool) : Prop := ∀ n, (∀ i, i ≤ 2 * n → y i = false) → y (2 * n + 1) = false

theorem solve210 : ∀ {a b : Bool}, xor true (!a && b) = false → a = false ∧ b = true := by decide

/-- Rule 210, seen from a place that moves to the right with speed one, keeps this property. -/
theorem EvenGap.step {y : Nat → Bool} (h : EvenGap y) : EvenGap fun i => xor (y i) (!(y (i + 1)) && y (i + 2)) := by
  intro n w
  have w : ∀ i, i ≤ 2 * n → xor (y i) (!(y (i + 1)) && y (i + 2)) = false := w
  show xor (y (2 * n + 1)) (!(y (2 * n + 1 + 1)) && y (2 * n + 1 + 2)) = false
  cases e : y 0
  · have all : ∀ k, k ≤ n + 1 → ∀ i, i ≤ 2 * k → y i = false := by
      intro k
      induction k with
      | zero => intro _ i hi; rwa [show i = 0 by omega]
      | succ k ih =>
        intro hk i hi
        have ih := ih (by omega)
        have a := h k ih
        have b := w (2 * k) (by omega)
        rw [ih (2 * k) (by omega), a] at b
        have b : y (2 * k + 2) = false := by simpa using b
        rcases (by omega : i ≤ 2 * k ∨ i = 2 * k + 1 ∨ i = 2 * k + 2) with e | e | e
        · exact ih i e
        · rw [e]; exact a
        · rw [e]; exact b
    have all := all (n + 1) (Nat.le_refl _)
    rw [all (2 * n + 1) (by omega), all (2 * n + 1 + 1) (by omega), show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, h (n + 1) all]
    rfl
  · have alt : ∀ k, k ≤ n → y (2 * k + 1) = false ∧ y (2 * k + 2) = true := by
      intro k
      induction k with
      | zero => intro _; have a := w 0 (by omega); rw [e] at a; exact solve210 a
      | succ k ih =>
        intro hk
        have a := w (2 * k + 2) (by omega)
        rw [(ih (by omega)).2] at a
        exact solve210 a
    rw [(alt n (Nat.le_refl _)).1, show 2 * n + 1 + 1 = 2 * n + 2 by omega, (alt n (Nat.le_refl _)).2]
    rfl

theorem run_right_edge (t : Nat) : run g210 t t = true := by
  rw [(run210_eq t t).1, ← run_symm g90 (by decide) t t]
  exact run_left_edge g90 rfl rfl t

section
variable {x : Int → Bool} (left : ∀ p, p < 0 → x p = false) (zero : x 0 = true)
include left zero

/-- **The rest of the row is hidden.** Under Rule 210 let the leftmost black cell be at `0` and let the next one, if there is one, come
after an even number of white cells. At tick `t` all cells at or left of `t` are those of the single black cell, whatever the row is further
to the right. -/
theorem hidden (gap : EvenGap fun i : Nat => x (1 + i)) :
    ∀ t : Nat, (∀ p : Int, p ≤ t → evolG g210 x t p = run g210 t p) ∧ EvenGap fun i : Nat => evolG g210 x t (t + 1 + i)
  | 0 => by
    refine ⟨fun p hp => ?_, by simpa [evolG] using gap⟩
    show x p = decide (p = 0)
    by_cases e : p = 0
    · rw [e, zero]; rfl
    · rw [left p (by omega), decide_eq_false e]
  | t + 1 => by
    obtain ⟨same, gap⟩ := hidden gap t
    have edge : evolG g210 x t t = true := (same t (Int.le_refl _)).trans (run_right_edge t)
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases (by omega : p + 1 ≤ t ∨ p = t ∨ p = t + 1) with h | h | h
      · show xor (evolG g210 x t (p - 1)) (g210 (evolG g210 x t p) (evolG g210 x t (p + 1))) =
          xor (run g210 t (p - 1)) (g210 (run g210 t p) (run g210 t (p + 1)))
        rw [same (p - 1) (by omega), same p (by omega), same (p + 1) h]
      · show xor (evolG g210 x t (p - 1)) (g210 (evolG g210 x t p) (evolG g210 x t (p + 1))) =
          xor (run g210 t (p - 1)) (g210 (run g210 t p) (run g210 t (p + 1)))
        rw [same (p - 1) (by omega), h, edge, run_right_edge t]
        rfl
      · rw [show p = ((t + 1 : Nat) : Int) by omega, run_right_edge]
        show xor (evolG g210 x t (((t + 1 : Nat) : Int) - 1))
          (g210 (evolG g210 x t ((t + 1 : Nat) : Int)) (evolG g210 x t (((t + 1 : Nat) : Int) + 1))) = true
        have next : evolG g210 x t ((t + 1 : Nat) : Int) = false → evolG g210 x t (((t + 1 : Nat) : Int) + 1) = false := by
          intro w
          have := gap 0 fun i hi => by rw [show i = 0 by omega]; exact w
          exact this
        rw [show ((t + 1 : Nat) : Int) - 1 = t by omega, edge]
        cases a : evolG g210 x t ((t + 1 : Nat) : Int)
        · rw [next a]; rfl
        · rfl
    · have : (fun i : Nat => evolG g210 x (t + 1) (((t + 1 : Nat) : Int) + 1 + i)) =
          fun i => xor (evolG g210 x t (t + 1 + (i : Nat))) (!(evolG g210 x t (t + 1 + (i + 1 : Nat))) &&
            evolG g210 x t (t + 1 + (i + 2 : Nat))) := by
        funext i
        show xor (evolG g210 x t (((t + 1 : Nat) : Int) + 1 + i - 1)) (g210 (evolG g210 x t (((t + 1 : Nat) : Int) + 1 + i))
          (evolG g210 x t (((t + 1 : Nat) : Int) + 1 + i + 1))) = _
        rw [show ((t + 1 : Nat) : Int) + 1 + i - 1 = t + 1 + (i : Nat) by omega,
          show ((t + 1 : Nat) : Int) + 1 + i + 1 = t + 1 + (i + 2 : Nat) by omega,
          show ((t + 1 : Nat) : Int) + 1 + i = t + 1 + (i + 1 : Nat) by omega]
        rfl
      rw [this]
      exact gap.step

/-- The column of the leftmost black cell is white from tick `1` on. -/
theorem center_white (gap : EvenGap fun i : Nat => x (1 + i)) (t : Nat) : evolG g210 x (t + 1) 0 = false := by
  rw [(hidden left zero gap (t + 1)).1 0 (by omega)]
  exact center210 t

/-- **Half of all right halves show the same.** Under Rule 210 let the leftmost black cell be at `0` and let the cell at `1` be black too.
Then, whatever the cells from `2` on are, column `0` is white from tick `1` on, column `1` is that of the single black cell from tick `1` on,
and column `1` is not eventually periodic. -/
theorem black_black (one : x 1 = true) : (∀ t : Nat, evolG g210 x (t + 1) 0 = false) ∧
    (∀ t : Nat, evolG g210 x (t + 1) 1 = run g210 (t + 1) 1) ∧ ¬ EventuallyPeriodic fun t => evolG g210 x t 1 := by
  have gap : EvenGap fun i : Nat => x (1 + i) := fun n w => absurd (w 0 (by omega)) (by simp [one])
  have white := center_white left zero gap
  refine ⟨white, fun t => (hidden left zero gap (t + 1)).1 1 (by omega), fun h => ?_⟩
  have c : EventuallyPeriodic fun t => evolG g210 x t 0 := ⟨1, 1, by omega, fun t ht => by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact (white (s + 1)).trans (white s).symm⟩
  exact absurd (one_column rfl rfl zero left c h) (by decide)

end

/-! ### Rule 30 -/

/-- **Under Rule 30 nothing hides the row like this.** If the cell `a + t` is black at every tick `t`, then the row is white right of `a`. -/
theorem or_front {x : Int → Bool} {a : Int} (front : ∀ t : Nat, evolG g30 x t (a + t) = true) : ∀ i : Nat, x (a + 1 + i) = false := by
  have step : ∀ (t i : Nat), evolG g30 x (t + 1) (a + (t + 1 : Nat) + i) =
      xor (evolG g30 x t (a + t + i)) (evolG g30 x t (a + t + (i + 1 : Nat)) || evolG g30 x t (a + t + (i + 2 : Nat))) := by
    intro t i
    show xor (evolG g30 x t (a + (t + 1 : Nat) + i - 1)) (g30 (evolG g30 x t (a + (t + 1 : Nat) + i))
      (evolG g30 x t (a + (t + 1 : Nat) + i + 1))) = _
    rw [show a + ((t + 1 : Nat) : Int) + i - 1 = a + t + i by omega, show a + ((t + 1 : Nat) : Int) + i + 1 = a + t + (i + 2 : Nat) by omega,
      show a + ((t + 1 : Nat) : Int) + i = a + t + (i + 1 : Nat) by omega]
    rfl
  have white : ∀ i, (∀ t : Nat, evolG g30 x t (a + t + (i + 1 : Nat)) = false) ∧ ∀ t : Nat, evolG g30 x t (a + t + (i + 2 : Nat)) = false := by
    intro i
    induction i with
    | zero =>
      have both : ∀ t : Nat, evolG g30 x t (a + t + (0 + 1 : Nat)) = false ∧ evolG g30 x t (a + t + (0 + 2 : Nat)) = false := by
        intro t
        have h := step t 0
        rw [show a + ((t + 1 : Nat) : Int) + (0 : Nat) = a + (t + 1 : Nat) by omega, front, show a + (t : Int) + (0 : Nat) = a + t by omega,
          front] at h
        revert h
        cases evolG g30 x t (a + t + (0 + 1 : Nat)) <;> cases evolG g30 x t (a + t + (0 + 2 : Nat)) <;> simp
      exact ⟨fun t => (both t).1, fun t => (both t).2⟩
    | succ i ih =>
      refine ⟨ih.2, fun t => ?_⟩
      have h := step t (i + 1)
      rw [ih.1 (t + 1), ih.1 t, show i + 1 + 1 = i + 2 by omega, ih.2 t] at h
      simpa using h.symm
  intro i
  have := (white i).1 0
  rwa [show a + ((0 : Nat) : Int) + (i + 1 : Nat) = a + 1 + i by omega] at this

end Ruliology.CellularAutomata.Rule30Rule210Coins
