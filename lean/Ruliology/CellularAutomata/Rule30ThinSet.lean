module

public import Ruliology.CellularAutomata.Rule30LeftBand

/-!
# Rule 30 at all but a thin set of left cells is not enough for Problem 1

Every cell left of the center has its own fixed rule, here Rule 30 or Rule 150, and the left half is white at the start. The center follows Rule 30, and nothing is asked of the
cells right of it. These are mixtures in the sense of `Rule30LeftBand.Mix`.

* `thin_set`: let `S` be any set of cells from 2 on without neighbors. With Rule 150 at some of the cells `-k`, `k ∈ S`, and Rule 30 at all other left cells, the center can be
  black exactly at the ticks `0`, `1` and `2k` with `k ∈ S`.
* `all_but_one_in`: for every `m` and every `s ≥ 2` the center can repeat with period `2s` from tick `2m+2` on, with Rule 30 at the cells `-1, …, -m` and at all further left
  cells except some multiples of `s`. The left neighbor of the center then never repeats.

So a proof of Problem 1 that looks only at the left half and at the rule of the center must fail as soon as one left cell in `s` may follow Rule 150, however large `s` is.

**The proof.** Cell `-k` turns black at tick `k` and sees itself and its right neighbor black then, if that neighbor follows Rule 30. This is the only case in which Rules 30
and 150 differ. The choice at cell `-k` changes cell `-1` at tick `2k` for certain and nothing at cell `-1` before (`same`, `flip`). So every black tick of the center is repaired
by one cell, one after the other (`repaired`). At the white ticks the free right neighbor does it.

**Related modules.** `Rule30SelfCopy.centre_white` has an eventually white center from one black cell on the whole line, with Rule 30 on half of all columns and Rule 150 on the
others. Here Rule 150 can be as rare as one wants, but only the left half is treated. `Rule30AnyWindow` has complete worlds with Rule 30 in a window of any size.
`Rule30ZeroBoundaryBarriers` and `Rule30CABarriers` have barriers of other kinds for the left half.

**Limits.** Which cells follow Rule 150 is the result of a construction, no formula is given, and it is not shown that the right half can follow Rule 30 too. Nothing here
decides Problem 1.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ThinSet

open Rule30Jen (EventuallyPeriodic)
open Rule30LeftBand (Mix)

/-- what a left cell adds to its left neighbor: Rule 150 if `d`, else Rule 30 -/
def inner (d a b : Bool) : Bool := if d then xor a b else a || b

theorem inner_white (d b : Bool) : inner d false b = b := by cases d <;> cases b <;> rfl

/-- The left half beside the column `c`, white at the start. `run c D t d` is the color of cell `-d` at tick `t`. Cell `-d` follows Rule 150 if `D d`, else
Rule 30. -/
def run (c D : Nat → Bool) : Nat → Nat → Bool
  | 0, d => if d = 0 then c 0 else false
  | t+1, d => if d = 0 then c (t+1) else xor (run c D t (d+1)) (inner (D d) (run c D t d) (run c D t (d-1)))

variable {c D E : Nat → Bool}

theorem run_zero (t : Nat) : run c D t 0 = c t := by cases t <;> simp [run]

theorem run_succ (t : Nat) {d : Nat} (h : 1 ≤ d) :
    run c D (t+1) d = xor (run c D t (d+1)) (inner (D d) (run c D t d) (run c D t (d-1))) := by
  rw [run, ite_eq_right (by omega)]

/-- cell `-d` is white before tick `d` … -/
theorem before : ∀ t d, t < d → run c D t d = false
  | 0, d, h => by rw [run, ite_eq_right (by omega)]
  | t+1, d, h => by
    rw [run_succ t (by omega), before t (d+1) (by omega), before t d (by omega), before t (d-1) (by omega), inner_white]; rfl

/-- … and black at tick `d` -/
theorem edge (c0 : c 0 = true) : ∀ d, run c D d d = true
  | 0 => c0
  | d+1 => by
    rw [run_succ d (by omega), before d (d+1+1) (by omega), before d (d+1) (by omega), Nat.add_sub_cancel, edge c0 d, inner_white]; rfl

/-- the right neighbor of the leftmost black cell is black too, if it follows Rule 30 -/
theorem second (c0 : c 0 = true) {d : Nat} (h : 1 ≤ d) (rule30 : D d = false) : run c D (d+1) d = true := by
  rw [run_succ d h, before d (d+1) (by omega), edge c0 d, rule30]; simp [inner]

/-- Two choices that agree before cell `k` agree wherever tick plus distance is at most `2k`. -/
theorem same {k : Nat} (h : ∀ j, j < k → D j = E j) : ∀ t d, t + d ≤ 2*k → run c D t d = run c E t d
  | 0, d, _ => by simp [run]
  | t+1, d, ht => by
    by_cases d0 : d = 0
    · rw [d0, run_zero, run_zero]
    · rw [run_succ t (by omega), run_succ t (by omega), same h t (d+1) (by omega), same h t d (by omega), same h t (d-1) (by omega)]
      by_cases dk : d < k
      · rw [h d dk]
      · rw [before t d (by omega), inner_white, inner_white]

/-- The choice at cell `k` changes cell `-d` at tick `2k + 1 - d` for certain. -/
theorem flip {k : Nat} (c0 : c 0 = true) (k2 : 2 ≤ k) (h : ∀ j, j < k → D j = E j) (calm : E (k-1) = false) (differ : D k = !E k) :
    ∀ i, i < k → run c D (k+1+i) (k-i) = !run c E (k+1+i) (k-i)
  | 0, _ => by
    have s := second (D := D) c0 (d := k-1) (by omega) (by rw [h _ (by omega), calm])
    have s' := second (D := E) c0 (d := k-1) (by omega) calm
    rw [show k-1+1 = k by omega] at s s'
    rw [Nat.add_zero, Nat.sub_zero, run_succ k (by omega), run_succ k (by omega), before k (k+1) (by omega), before k (k+1) (by omega), edge c0, edge c0,
      s, s', differ]
    cases E k <;> rfl
  | i+1, hi => by
    have ih := flip c0 k2 h calm differ i (by omega)
    rw [show k+1+(i+1) = k+1+i+1 by omega, run_succ _ (by omega), run_succ _ (by omega), show k-(i+1)+1 = k-i by omega, ih,
      same h _ (k-(i+1)) (by omega), same h _ (k-(i+1)-1) (by omega), h _ (by omega), Bool.not_xor]

/-! ### Choosing the cells one after the other -/

/-- The choice for the cells before `k`: cell `-k` follows Rule 150 if it is free (`S`) and cell `-1` would be white at tick `2k` otherwise. -/
def pick (c S : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, j => if j = k then S k && !run c (pick c S k) (2*k) 1 else pick c S k j

/-- the whole choice -/
def choice (c S : Nat → Bool) (j : Nat) : Bool := pick c S (j+1) j

variable {S : Nat → Bool}

theorem pick_late : ∀ {k j : Nat}, k ≤ j → pick c S k j = false
  | 0, _, _ => rfl
  | k+1, j, h => by rw [pick, ite_eq_right (by omega), pick_late (by omega)]

theorem pick_eq : ∀ {k j : Nat}, j < k → pick c S k j = choice c S j
  | k+1, j, h => by
    by_cases e : j = k
    · rw [e]; rfl
    · rw [pick, ite_eq_right e, pick_eq (by omega)]

theorem choice_free {k : Nat} (h : choice c S k = true) : S k = true := by
  rw [choice, pick, ite_eq_left rfl] at h
  exact (Bool.and_eq_true_iff.1 h).1

/-- **Every free cell repairs its tick.** -/
theorem repaired (c0 : c 0 = true) (free : ∀ k, S k = true → 2 ≤ k ∧ S (k-1) = false) {k : Nat} (h : S k = true) :
    run c (choice c S) (2*k) 1 = true := by
  obtain ⟨k2, calm⟩ := free k h
  rw [same (k := k+1) (E := pick c S (k+1)) (fun j hj => (pick_eq hj).symm) _ _ (by omega)]
  have old : ∀ j, j < k → pick c S (k+1) j = pick c S k j := fun j hj => by rw [pick, ite_eq_right (by omega)]
  cases v : run c (pick c S k) (2*k) 1 with
  | true =>
    rw [same (k := k+1) (E := pick c S k) (fun j hj => ?_) _ _ (by omega), v]
    by_cases e : j = k
    · rw [e, pick, ite_eq_left rfl, v, pick_late (Nat.le_refl k)]; simp
    · exact old j (by omega)
  | false =>
    have quiet : pick c S k (k-1) = false := by
      rw [pick_eq (by omega)]
      cases q : choice c S (k-1) with
      | false => rfl
      | true => rw [choice_free q] at calm; cases calm
    have f := flip c0 k2 old quiet (by rw [pick, ite_eq_left rfl, v, h, pick_late (Nat.le_refl k)]; rfl) (k-1) (by omega)
    rwa [show k+1+(k-1) = 2*k by omega, show k-(k-1) = 1 by omega, v] at f

/-! ### The theorem -/

/-- **A thin set of exceptions.** Let `S` be any set of cells from 2 on without neighbors. Then there are `D ⊆ S` and a world whose left half is white at the
start and follows Rule 150 at the cells `-k` with `k ∈ D` and Rule 30 at all other left cells, and whose center follows Rule 30 and is black exactly at the ticks
`0`, `1` and `2k` with `k ∈ S`. Nothing is asked of the cells right of the center. -/
theorem thin_set (S : Nat → Bool) (free : ∀ k, S k = true → 2 ≤ k ∧ S (k-1) = false) : ∃ (D : Nat → Bool) (x : Nat → Int → Bool),
    (∀ k, D k = true → S k = true) ∧ Mix x (fun p a b => if D p.natAbs then xor a b else a || b) ∧
      (∀ t, x (t+1) 0 = xor (x t (-1)) (x t 0 || x t 1)) ∧ ∀ t, x t 0 = (decide (t < 2) || (t % 2 == 0 && S (t/2))) := by
  let c : Nat → Bool := fun t => decide (t < 2) || (t % 2 == 0 && S (t/2))
  have c0 : c 0 = true := by simp [c]
  have s0 : S 0 = false := by
    cases h : S 0 with
    | false => rfl
    | true => have := (free 0 h).1; omega
  have s1 : S 1 = false := by
    cases h : S 1 with
    | false => rfl
    | true => have := (free 1 h).1; omega
  let D := choice c S
  let y := run c D
  let x : Nat → Int → Bool := fun t p => if p ≤ 0 then y t p.natAbs else xor (c (t+1)) (y t 1)
  have left : ∀ t (d : Nat), x t (-(d:Int)) = y t d := fun t d => by
    simp only [x]; rw [ite_eq_left (by omega)]; congr 1; omega
  refine ⟨D, x, fun k h => choice_free h, ⟨fun p hp => ?_, fun t p hp => ?_, fun p r => ?_⟩, fun t => ?_, fun t => ?_⟩
  · obtain ⟨d, rfl⟩ : ∃ d : Nat, p = -(d:Int) := ⟨p.natAbs, by omega⟩
    rw [left]; exact before 0 d (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d : Nat, p = -(d:Int) := ⟨p.natAbs, by omega⟩
    rw [left, show -(d:Int)-1 = -((d+1 : Nat):Int) by omega, show -(d:Int)+1 = -((d-1 : Nat):Int) by omega, left, left, left]
    show run c D (t+1) d = _
    rw [run_succ t (by omega), Int.natAbs_neg, Int.natAbs_natCast]; rfl
  · split <;> simp
  · have e0 : ∀ t, x t 0 = c t := fun t => (left t 0).trans (run_zero t)
    have e1 : x t (-1) = y t 1 := left t 1
    have e2 : x t 1 = xor (c (t+1)) (y t 1) := by simp [x]
    rw [e0, e0, e1, e2]
    cases h : c t with
    | false => cases c (t+1) <;> cases y t 1 <;> rfl
    | true =>
      suffices y t 1 = !c (t+1) by rw [this]; cases c (t+1) <;> rfl
      simp only [c, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with h | ⟨h2, h⟩
      · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
        · rw [show y 0 1 = false from before 0 1 (by omega)]; simp [c]
        · rw [show y 1 1 = true from edge c0 1]; simp [c, s1]
      · have k2 := (free _ h).1
        have r := repaired (c := c) c0 free h
        rw [show 2*(t/2) = t by omega] at r
        rw [show y t 1 = true from r]
        simp [c, show ¬ t+1 < 2 by omega, show (t+1)%2 = 1 by omega]
  · exact (left t 0).trans (run_zero t)

/-- **Rule 30 at all left cells but one in `s`.** For every `m` and every `s ≥ 2` there is a world whose left half is white at the start and follows Rule 30 at
all cells except some of the cells `-k` with `k > m` and `k` a multiple of `s`, which follow Rule 150. Its center follows Rule 30 and is black exactly at the
multiples of `2s`, from tick `2m + 2` on. The left neighbor of the center is not eventually periodic. -/
theorem all_but_one_in (m s : Nat) (hs : 2 ≤ s) : ∃ (D : Nat → Bool) (x : Nat → Int → Bool),
    (∀ k, D k = true → m < k ∧ k % s = 0) ∧ Mix x (fun p a b => if D p.natAbs then xor a b else a || b) ∧
      (∀ t, x (t+1) 0 = xor (x t (-1)) (x t 0 || x t 1)) ∧ (∀ t, 2*m+2 ≤ t → x t 0 = decide (t % (2*s) = 0)) ∧
      ¬ EventuallyPeriodic fun t => x t (-1) := by
  obtain ⟨D, x, dS, mix, rule, center⟩ := thin_set (fun k => decide (m < k ∧ k % s = 0)) fun k h => by
    have ⟨h1, h2⟩ := of_decide_eq_true h
    have d := Nat.dvd_of_mod_eq_zero h2
    have := Nat.le_of_dvd (by omega) d
    refine ⟨by omega, decide_eq_false fun ⟨_, h4⟩ => ?_⟩
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_sub d (Nat.dvd_of_mod_eq_zero h4)))
    omega
  have late : ∀ t, 2*m+2 ≤ t → x t 0 = decide (t % (2*s) = 0) := fun t ht => by
    rw [center, Nat.mod_mul, decide_eq_false (show ¬ t < 2 by omega), Bool.false_or]
    by_cases e : t % 2 = 0
    · rw [e]; simp only [show m < t/2 by omega, true_and, beq_self_eq_true, Bool.true_and, Nat.zero_add]; congr 1; exact propext (by omega)
    · simp [e]
  refine ⟨D, x, fun k h => of_decide_eq_true (dS k h), mix, rule, late, fun ⟨T, P, hP, h⟩ => ?_⟩
  have per : ∀ t, 2*m+2 ≤ t → x (t+2*s) 0 = x t 0 := fun t ht => by rw [late t ht, late _ (by omega), Nat.add_mod_right]
  obtain ⟨T', P', hP', h0, h1⟩ := Rule30Jen.common_period (f := fun t => x t 0) (g := fun t => x t (-1)) ⟨2*m+2, 2*s, by omega, per⟩ ⟨T, P, hP, h⟩
  have := (Rule30LeftBand.pair mix hP' h0 h1 0).1
  rw [center] at this; simp at this

end Ruliology.CellularAutomata.Rule30ThinSet
