module

public import Ruliology.CellularAutomata.Rule30HalfOfStarts
public import Ruliology.CellularAutomata.Rule30AlternatingStarts
public import Ruliology.CellularAutomata.Rule30TailRigidity

/-!
# Rule 30: at most three sevenths of all finite starts repeat in a given column

A start is a row on `m` cells, white elsewhere, written as a number `0 < z < 2 ^ m` (`Rule30StartRepair.row`: digit
`i` is the cell `i`). Fix any column `c`, for example the middle one. "Repeats" means: is eventually periodic, with
any period and any starting time.

* `three_sevenths`: of the `2 ^ m - 1` starts on `m` cells at most `(3 * 2 ^ m + 2) / 7` repeat in column `c`. With
  Jen's theorem alone the bound is `2 ^ (m - 1)` (`Rule30HalfOfStarts.half`).
* `one_column`: two finite rows with the same checkerboard completion (`Rule30CheckerboardNormalForm.complete`) cannot
  repeat in two different columns. The case of added stripes is `Rule30AlternatingStarts.one_column`.

**Method.** Two steps lead from a row to a new row that repeats in the same column. One is the next row (one tick, two
cells longer). The other one is `longer`: the row with the same completion that ends one cell further right, so an end
`0 1` becomes `0 1 1` and an end `1 1` becomes `1 0 1`. Let `R m` be the largest number of starts on `m` cells that
repeat in one column.
* Some starts are the next row of a row `y`, made one cell longer (`Grown`). Then `y` lies on the `m - 3` cells
  `1, …, m - 3` and repeats in the same column. So there are at most `R (m - 3)` of them (`grown`).
* Let any other start have `v` free cells on its left and `w` free cells on its right. Make it `v` cells longer, then
  take `w / 2` ticks (rounded down). The new row has length `m` or `m - 1`. Different starts give new rows that are
  different (`one_to_one`) and are not translates of each other, because they repeat in the same column (Jen's
  theorem). So there are at most as many of these starts as rows of the two lengths with both end cells black
  (`not_grown`). For `m ≥ 3` these are `3 * 2 ^ (m - 3)`.

So `R m ≤ R (m - 3) + 3 * 2 ^ (m - 3)`, and the bound follows by induction (`count`).

**Where the OR matters.** Only in `longer`: a black cell hides its right neighbor. The proof does not carry over to
Rules 90 and 150. There the starts `1` and `1 0 1`, which have the same completion, repeat in two different columns,
by symmetry each of them in its own middle (for Rule 90 see `Rule30AlternatingStarts.alternating_rule90`). The bound
itself still holds there, for another reason (not proved here): the repeating rows and the white row form a group.

**What this does not show.** It gives no single start with a center that never repeats, and nothing about the single
black cell. Whether the share of the starts on `[-n, n]` that repeat in the middle tends to `0` is open here. Jen's
theorem and the two steps alone give no better bound: for every `m` and `c` they allow `(3 * 2 ^ m + 2) / 7` starts,
rounded down (not proved here; checked by computer for `m ≤ 12`).

**Related work.** That rows with the same completion have the same columns is `Rule30CheckerboardNormalForm`. That at most
one column of a finite row repeats is due to E. Jen: *Aperiodicity in one-dimensional cellular automata*, Los Alamos
report LA-UR-90-761 (1990), Proposition 3, which refers to J. Stat. Phys. 43 (1986), 219-242.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30StartsThreeSevenths
open Rule30Jen Rule30Realization Rule30FiniteRoots Rule30CheckerboardNormalForm
open Rule30StartRepair (row row_nat Repeats)

/-- Column `c` of the row `x` is eventually periodic. For a start `z`, `Repeats z c` is `Rep (row z) c`. -/
def Rep (x : Int → Bool) (c : Int) : Prop := EventuallyPeriodic fun t => evol x t c

theorem tip {x : Int → Bool} {l r : Int} (h : Span x l r) : HasRightTip x r := ⟨h.right_black, h.right_white⟩

/-- Rows with the same checkerboard completion repeat in the same columns. -/
theorem rep_iff {x y : Int → Bool} {r s : Int} (hx : HasRightTip x r) (hy : HasRightTip y s)
    (h : complete x r = complete y s) (c : Int) : Rep x c ↔ Rep y c :=
  Rule30AlternatingStarts.eventually_iff (c - min r s + 1).toNat fun t _ =>
    fiber_agree_halfline hx hy h t c (by omega)

/-- **One column for all rows with the same completion.** If the finite row `x` repeats in column `c` and a row `y` with
the same checkerboard completion repeats in column `d`, then `c = d`. -/
theorem one_column {x y : Int → Bool} {l r s : Int} (hx : Span x l r) (hy : HasRightTip y s)
    (h : complete x r = complete y s) {c d : Int} (hc : Rep x c) (hd : Rep y d) : c = d :=
  Rule30FiniteConfigs.periodic_column_unique hx.left_black hx.left_white c d hc ((rep_iff (tip hx) hy h d).2 hd)

theorem rep_evol (x : Int → Bool) (n : Nat) (c : Int) : Rep (evol x n) c ↔ Rep x c := by
  simp only [Rep, evol_add]
  refine ⟨Rule30TailRigidity.eventuallyPeriodic_of_add (f := fun t => evol x t c) n, fun ⟨T, P, hP, h⟩ => ?_⟩
  exact ⟨T, P, hP, fun t ht => (congrArg (evol x · c) (Nat.add_assoc n t P)).symm.trans (h (n + t) (by omega))⟩

theorem rep_translate {x : Int → Bool} {c : Int} (k : Int) (h : Rep x c) : Rep (translate k x) (c + k) := by
  simpa only [Rep, evol_translate, translate, show c + k - k = c by omega] using h

/-! ### Longer rows -/

/-- The row `x` with last black cell `r`, made `k` cells longer: its checkerboard completion, cut at `r + k`. -/
def longer (x : Int → Bool) (r : Int) (k : Nat) : Int → Bool := truncate (complete x r) (r + k)

theorem longer_tip (x : Int → Bool) (r : Int) (k : Nat) : HasRightTip (longer x r k) (r + k) :=
  ⟨by simp [longer, truncate], fun p hp => by
    rw [longer, truncate, ite_eq_right (by omega), decide_eq_false (by omega)]⟩

/-- The completion stays the same. -/
theorem complete_longer (x : Int → Bool) (r : Int) (k : Nat) : complete (longer x r k) (r + k) = complete x r := by
  have board : ∀ p, r - 1 ≤ p → complete x r p = cb (phaseAt x r) p := by
    intro p hp
    rcases Int.lt_or_le p r with h | h
    · obtain rfl : p = r - 1 := by omega
      rw [complete, ite_eq_left h, cb_phaseAt_pred]
    · rw [complete, ite_eq_right (by omega)]
  have ph : phaseAt (longer x r k) (r + k) = phaseAt x r := by
    rw [phaseAt, longer, truncate, ite_eq_left (by omega), board _ (by omega), cb]
    cases phaseAt x r <;> cases decide ((r + k - 1) % 2 = 0) <;> rfl
  funext p
  rw [complete, ph]
  split
  · rw [longer, truncate, ite_eq_left ‹_›]
  · exact (board p (by omega)).symm

/-- So does the first black cell. -/
theorem longer_span {x : Int → Bool} {l r : Int} (h : Span x l r) (k : Nat) : Span (longer x r k) l (r + k) := by
  have o := h.ordered
  have t := longer_tip x r k
  refine ⟨by omega, ?_, t.1, fun p hp => ?_, t.2⟩
  · by_cases c : l = r + k
    · rw [c, t.1]
    rw [longer, truncate, ite_eq_left (by omega), complete]
    split
    · exact h.left_black
    · obtain rfl : l = r := by omega
      have q : decide ((l - 1) % 2 = 0) = !decide (l % 2 = 0) := by
        rw [← decide_not]; exact decide_eq_decide.2 (by omega)
      rw [cb, phaseAt, h.left_white _ (by omega), q]
      cases decide (l % 2 = 0) <;> rfl
  · rw [longer, truncate, ite_eq_left (by omega), complete, ite_eq_left (by omega), h.left_white p hp]

/-- A row is given by its completion and its last black cell. -/
theorem eq_of_complete {x y : Int → Bool} {r : Int} (hx : HasRightTip x r) (hy : HasRightTip y r)
    (h : complete x r = complete y r) : x = y := by
  funext p
  have := congrFun h p
  rcases Int.lt_trichotomy p r with c | c | c
  · rwa [complete, complete, ite_eq_left c, ite_eq_left c] at this
  · rw [c, hx.1, hy.1]
  · rw [hx.2 p c, hy.2 p c]

/-! ### The count -/

/-- A row is grown if it is the next row of some row, made one cell longer. -/
def Grown (x : Int → Bool) : Prop := ∃ y l r, Span y l r ∧ x = longer (evol y 1) (r + 1) 1

/-- Make `x` longer by `v` cells and take `b` ticks; make `y` longer by `v + d` cells and take `b + d` ticks. If this
gives the same row, then `x` is `y` after `d` ticks, made `d` cells longer. So `x` is grown, or `d = 0` and `x = y`. -/
theorem one_to_one {x y : Int → Bool} {l r l' r' : Int} {v b d : Nat} (hx : Span x l r) (hy : Span y l' r')
    (e : evol (longer x r v) b = evol (longer y r' (v + d)) (b + d)) (n : ¬ Grown x) : x = y := by
  have s := longer_span hy (v + d)
  rw [Nat.add_comm b d, ← evol_add] at e
  have e := finite_evol_injective ⟨_, _, longer_span hx v⟩ (finite_evol ⟨_, _, s⟩ d) b e
  have q := (span_unique (e ▸ longer_span hx v) (span_evol s d)).2
  have k := complete_longer x r v
  rw [e, q, ← complete_evol_comm (tip s) d, complete_longer] at k
  cases d with
  | zero =>
    obtain rfl : r = r' := by omega
    exact eq_of_complete (tip hx) (tip hy) k.symm
  | succ d =>
    have t := span_evol (longer_span hy d) d
    refine (n ⟨_, _, _, t, ?_⟩).elim
    obtain rfl : r = r' + d + d + 1 + (1 : Nat) := by omega
    refine eq_of_complete (tip hx) (longer_tip ..) ?_
    have h := complete_evol_comm (tip (longer_span hy d)) d
    rw [complete_longer] at h
    have g := complete_evol_comm (tip t) 1
    rw [← h, evol_add] at g
    exact k.symm.trans (g.trans (complete_longer ..).symm)

/-- The row `x` lies on the `m` cells `a, a + 1, …, a + m - 1` and repeats in column `c`. -/
def On (a : Int) (m : Nat) (c : Int) (x : Int → Bool) : Prop :=
  ∃ l r, Span x l r ∧ a ≤ l ∧ r < a + m ∧ Rep x c

/-- Choose a partner for each row of a list. -/
theorem pick {L : List (Int → Bool)} {R : (Int → Bool) → (Int → Bool) → Prop} (h : ∀ x, x ∈ L → ∃ y, R x y) :
    ∃ g : (Int → Bool) → Int → Bool, ∀ x, x ∈ L → R x (g x) := by
  refine (Classical.skolem (p := fun x y => x ∈ L → R x y)).1 fun x => ?_
  by_cases hx : x ∈ L
  · exact (h x hx).imp fun _ hy _ => hy
  · exact ⟨x, fun h => absurd h hx⟩

/-- **The grown rows** come from different rows on `m - 3` cells that repeat in the same column. -/
theorem grown {m : Nat} {a c : Int} {L : List (Int → Bool)} (hL : L.Nodup)
    (h : ∀ x, x ∈ L → Grown x ∧ On a m c x) :
    ∃ M : List (Int → Bool), M.Nodup ∧ M.length = L.length ∧ ∀ y, y ∈ M → On (a + 1) (m - 3) c y := by
  obtain ⟨g, hg⟩ := pick fun x hx => (h x hx).1
  refine ⟨L.map g, nodup_map_of_inj g hL fun x hx x' hx' e => ?_, by simp, fun y hy => ?_⟩
  · obtain ⟨l, r, s, q⟩ := hg x hx
    obtain ⟨l', r', s', q'⟩ := hg x' hx'
    rw [← e] at s' q'
    rw [q, q', (span_unique s s').2]
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨l, r, s, q⟩ := hg x hx
    obtain ⟨_, l', r', s', h1, h2, h3⟩ := h x hx
    have t := span_evol s 1
    have o := s.ordered
    rw [q] at s' h3
    have u := span_unique s' (longer_span t 1)
    exact ⟨l, r, s, by omega, by omega,
      (rep_evol _ 1 c).1 ((rep_iff (longer_tip ..) (tip t) (complete_longer ..) c).1 h3)⟩

/-- **The other rows** are at most as many as the rows with both end cells black of length `m + 1` or `m`. -/
theorem not_grown {m : Nat} {a c : Int} {L : List (Int → Bool)} (hL : L.Nodup)
    (h : ∀ x, x ∈ L → ¬ Grown x ∧ On a (m + 1) c x) : L.length ≤ widthCount (m + 1) + widthCount m := by
  -- the new row, moved so that its first black cell is `0`
  obtain ⟨g, hg⟩ := pick (L := L) (R := fun x y => ∃ (l r : Int) (v b n : Nat), Span x l r ∧ l = a + v ∧
      y = translate (b - l) (evol (longer x r v) b) ∧ Normal n y ∧ (n = m + 1 ∨ n = m)) fun x hx => by
    obtain ⟨_, l, r, s, h1, h2, _⟩ := h x hx
    obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l - a by omega)
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a + m - r by omega)
    have t := translate_span ((w / 2 : Nat) - l) (span_evol (longer_span s v) (w / 2))
    have o := s.ordered
    rw [show l - ((w / 2 : Nat) : Int) + ((w / 2 : Nat) - l) = 0 by omega, show r + (v : Int) + (w / 2 : Nat) +
      ((w / 2 : Nat) - l) = ((m + 1 - w % 2 : Nat) : Int) - 1 by omega] at t
    exact ⟨_, l, r, v, w / 2, _, s, by omega, rfl, t, by omega⟩
  have rep {x : Int → Bool} {l r : Int} (v b : Nat) (k : Int) (s : Span x l r) (h : Rep x c) :
      Rep (translate k (evol (longer x r v) b)) (c + k) :=
    rep_translate k ((rep_evol _ b c).2 ((rep_iff (longer_tip ..) (tip s) (complete_longer ..) c).2 h))
  have nd := nodup_map_of_inj g hL fun x hx x' hx' e => by
    obtain ⟨l, r, v, b, n, s, hv, q, sp, _⟩ := hg x hx
    obtain ⟨l', r', v', b', _, s', hv', q', _, _⟩ := hg x' hx'
    obtain ⟨n1, _, _, _, _, _, h1⟩ := h x hx
    obtain ⟨n2, _, _, _, _, _, h2⟩ := h x' hx'
    have j := one_column sp (tip sp) rfl (q ▸ rep v b (b - l) s h1) (e ▸ q' ▸ rep v' b' (b' - l') s' h2)
    rw [q, q', show (b' : Int) - l' = b - l by omega] at e
    have e := translate_injective _ e
    rcases Nat.le_total b b' with o | o <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le o
    · obtain rfl : v' = v + d := by omega
      exact one_to_one s s' e n1
    · obtain rfl : v = v' + d := by omega
      exact (one_to_one s' s e.symm n2).symm
  have := nd.length_le_of_subset (l₂ := allRows (m + 1) ++ allRows m) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨_, _, _, _, n, _, _, _, sp, rfl | rfl⟩ := hg x hx
    · exact List.mem_append_left _ ((mem_allRows ..).2 sp)
    · exact List.mem_append_right _ ((mem_allRows ..).2 sp)
  rwa [List.length_map, List.length_append, allRows_length, allRows_length] at this

/-- The bound for rows on any `m` neighboring cells. -/
theorem count (m : Nat) : ∀ (a c : Int) {L : List (Int → Bool)}, L.Nodup → (∀ x, x ∈ L → On a m c x) →
    7 * L.length ≤ 3 * 2 ^ m + 2 := by
  classical
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro a c L hL h
  cases m with
  | zero =>
    cases L with
    | nil => simp
    | cons x L =>
      obtain ⟨l, r, s, h1, h2, _⟩ := h x (List.mem_cons_self ..)
      have := s.ordered
      omega
  | succ m =>
  have split := List.length_eq_countP_add_countP (fun x => decide (Grown x)) (l := L)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at split
  obtain ⟨M, nd, len, hM⟩ := grown (hL.filter fun x => decide (Grown x)) fun x hx =>
    ⟨by simpa using (List.mem_filter.1 hx).2, h x (List.mem_filter.1 hx).1⟩
  have hA := ih (m + 1 - 3) (by omega) (a + 1) c nd hM
  have hB := not_grown (hL.filter fun x => decide ¬decide (Grown x) = true) fun x hx =>
    ⟨by simpa using (List.mem_filter.1 hx).2, h x (List.mem_filter.1 hx).1⟩
  rw [len] at hA
  rcases m with _ | _ | n
  · simp only [widthCount] at hB
    omega
  · simp only [widthCount] at hB
    omega
  · simp only [widthCount, Nat.pow_succ, show n + 1 + 1 + 1 - 3 = n by omega] at hA hB ⊢
    omega

/-- **At most three sevenths.** Of the numbers `1, …, 2 ^ m - 1`, read as starts on `m` cells, at most
`(3 * 2 ^ m + 2) / 7` have a repeating column `c`. -/
theorem three_sevenths (c : Int) (m : Nat) {L : List Nat} (hL : L.Nodup)
    (h : ∀ z, z ∈ L → z ≠ 0 ∧ z < 2 ^ m ∧ Repeats z c) : 7 * L.length ≤ 3 * 2 ^ m + 2 := by
  have nd := nodup_map_of_inj row hL fun z _ w _ e =>
    Nat.eq_of_testBit_eq fun i => by rw [← row_nat, ← row_nat, e]
  have := count m 0 c nd fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h0, h1, h2⟩ := h z hz
    obtain ⟨u, hu, v, rfl⟩ := Rule30HalfOfStarts.exists_shape z h0
    have le := Nat.mul_le_mul_left (2 ^ v) (Nat.log2_self_le (show u ≠ 0 by omega))
    rw [← Nat.pow_add] at le
    have lt := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (Nat.lt_of_le_of_lt le h1)
    exact ⟨_, _, Rule30HalfOfStarts.span_shape hu v, by omega, by omega, h2⟩
  rwa [List.length_map] at this

end Ruliology.CellularAutomata.Rule30StartsThreeSevenths
