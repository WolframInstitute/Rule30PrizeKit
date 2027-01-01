module

public import Ruliology.CellularAutomata.Rule30PairEcho
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30BinaryLimits
public import Ruliology.CellularAutomata.Rule30StripTrees

/-!
# Any mixture of Rule 30 and Rule 90 left of the center

Every cell left of the center has its own fixed rule, Rule 30 or Rule 90 (`Mix`). The left half is white at the start. Rule 30 at every cell is included
(`mix_rule30`), and so are the machines `Band m`: Rule 30 at the cells `-1-m, …, 1`, Rule 90 left of them. `Band 0` is `Three` of `Rule30PairEcho`. Nothing is
assumed about the right half, except where a theorem names the rules of the center and its right neighbor. Nothing here decides Problem 1.

* `deadline`: if the center and its left neighbor both have period `q` on the ticks `T ≤ t < E` with `2T + 2q ≤ E`, both are white there. For Rule 30 alone this is
  close to the deadline of `Rule30SidewaysLinearPeriodBounds`.
* `pair`: if both have a common period from some tick on, both are white at every tick.
* `constant`: if the center has one color from some tick on, it is white at every tick.
* `masked`: if the center has a period from some tick on and is not white at every tick, then the signal "center or right neighbor black" has no period from any
  tick on. For Rule 30 alone compare the masked form of Jen's theorem, `Rule30WallPotential.disagreement`.
* `Mix.excluded`: every word that strip trees exclude (`Rule30StripTrees.Excluded`) is excluded at the center beside every mixture.

* `same`: Rule 30 and `Band m` from the same row have the same center up to tick `2m + 5`, and no longer in general. So a word that breaks in some `Band m` by that
  tick does not repeat in Rule 30 (`rule30_of_deadline`).
* `barrier`: this bridge only restates its goal. For a sequence of colors and a start, some band has such an early deadline if and only if no Rule 30 row with a white
  left half has that center. The same holds with any other rule of the kind `Outer` in place of Rule 90 (`same_outer`), also if every outer cell just copies its right
  neighbor.

**Limits.** This is not a route to Problem 1. `Band m` is Rule 30 near the center only, and its center is that of Rule 30 for `2m + 5` ticks only. A word that is excluded
beside `Band m` by later ticks, even for every `m`, is not excluded in Rule 30 by anything here. An exclusion by an earlier tick would carry over, but by `barrier`
finding one is as hard as the statement on Rule 30 itself.

**Method.** Both columns hand their period to every column on the left. At the depth `T + q` a column is white for a whole period, since nothing has reached it
yet. Two white columns side by side make the next one on the right white, and this leads back to the center.

Not decided: whether a repeating center alone forces its left neighbor to repeat.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LeftBand

open Rule30PairEcho
open Rule30Realization (evol)

/-! ### The machines -/

/-- Rule 30 at the cells `-1-m, …, 1`, Rule 90 left of them. Nothing is assumed about the cells from `2` on. -/
structure Band (m : Nat) (x : Nat → Int → Bool) : Prop where
  west : ∀ t p, p < -1-(m:Int) → x (t+1) p = xor (x t (p-1)) (x t (p+1))
  rule30 : ∀ t p, -1-(m:Int) ≤ p → p ≤ 1 → x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1))

/-- Rule 30 at the cells `-1`, `0`, `1` -/
def Near (x : Nat → Int → Bool) : Prop := ∀ t p, -1 ≤ p → p ≤ 1 → x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1))

variable {x : Nat → Int → Bool}

theorem Band.near {m : Nat} (h : Band m x) : Near x := fun t p a b => h.rule30 t p (by omega) b

/-- one cell to the left stands the machine with one Rule 30 cell less -/
theorem Band.shift {m : Nat} (h : Band (m+1) x) : Band m (fun t p => x t (p-1)) where
  west t p hp := h.west t (p-1) (by omega) |>.trans (by
    rw [show p-1+1 = p+1-1 by omega])
  rule30 t p hp hq := (h.rule30 t (p-1) (by omega) (by omega)).trans (by
    rw [show p-1+1 = p+1-1 by omega])

theorem Band.three (h : Band 0 x) : Three x where
  west t p hp := h.west t p (by omega)
  left t := h.rule30 t (-1) (by omega) (by omega)
  zero t := h.rule30 t 0 (by omega) (by omega)
  one t := h.rule30 t 1 (by omega) (by omega)

/-- a cell of the band, read from the two cells to its right -/
theorem Band.read {m : Nat} (h : Band m x) {p : Int} (a : -1-(m:Int) ≤ p) (b : p ≤ 1) {t : Int} (ht : 0 ≤ t) :
    col x (p-1) t = xor (col x p (t+1)) (col x p t || col x (p+1) t) := by
  rw [col_succ ht, col_eq ht, col_eq ht, col_eq ht, h.rule30 _ _ a b]
  cases x t.toNat (p-1) <;> cases x t.toNat p <;> cases x t.toNat (p+1) <;> rfl

/-! ### A deadline, with one rule for each cell -/

/-- White at the start left of the center. Each cell `p < 0` has its own rule `xor left (G p self right)`, and a white cell lets its right neighbor through:
`G p false r = r`. Rule 30 is `G = or`, Rule 90 is `G p a b = b`. Nothing is assumed about the center and the cells right of it. -/
structure Mix (x : Nat → Int → Bool) (G : Int → Bool → Bool → Bool) : Prop where
  start : ∀ p, p < 0 → x 0 p = false
  step : ∀ t p, p < 0 → x (t+1) p = xor (x t (p-1)) (G p (x t p) (x t (p+1)))
  open_ : ∀ p r, G p false r = r

variable {G : Int → Bool → Bool → Bool}

theorem Mix.cone (h : Mix x G) : ∀ (t : Nat) (p : Int), p < -(t:Int) → x t p = false
  | 0, p, hp => h.start p (by omega)
  | t+1, p, hp => by
    rw [h.step t p (by omega), h.cone t (p-1) (by omega), h.cone t p (by omega), h.open_, h.cone t (p+1) (by omega)]; rfl

/-- a word with period `q` on `[T, E)` that is white for q ticks is white -/
theorem fill {c : Nat → Bool} {T E q : Nat} (hq : 0 < q) (per : ∀ t, T ≤ t → t + q < E → c (t+q) = c t)
    (w : ∀ t, T ≤ t → t < T + q → t < E → c t = false) : ∀ t, T ≤ t → t < E → c t = false := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro h1 h2
    by_cases h : t < T + q
    · exact w t h1 h h2
    · have := per (t-q) (by omega) (by omega)
      rw [show t - q + q = t by omega] at this
      rw [this]; exact ih (t-q) (by omega) (by omega) (by omega)

/-- **Deadline for every mixture.** If the center and its left neighbor both have period `q` on the ticks
`T ≤ t < E` with `2T + 2q ≤ E`, both are white there. -/
theorem deadline (h : Mix x G) {T E q : Nat} (hq : 0 < q) (hE : 2*T + 2*q ≤ E)
    (c : ∀ t, T ≤ t → t + q < E → x (t+q) 0 = x t 0) (a : ∀ t, T ≤ t → t + q < E → x (t+q) (-1) = x t (-1)) :
    ∀ t, T ≤ t → t < E → x t 0 = false ∧ x t (-1) = false := by
  -- column -d has period `q` on [T, E+1-d)
  have per : ∀ d : Nat, (∀ t, T ≤ t → t + q + d < E + 1 → t + q < E → x (t+q) (-(d:Int)) = x t (-(d:Int))) ∧
      (∀ t, T ≤ t → t + q + d < E → x (t+q) (-(d:Int)-1) = x t (-(d:Int)-1)) := by
    intro d
    induction d with
    | zero => exact ⟨fun t h1 _ h3 => c t h1 h3, fun t h1 h2 => a t h1 (by omega)⟩
    | succ d ih =>
      have e : -((d+1:Nat):Int) = -(d:Int)-1 := by omega
      rw [e]
      refine ⟨fun t h1 h2 _ => ih.2 t h1 (by omega), fun t h1 h2 => ?_⟩
      have s1 := h.step t (-(d:Int)-1) (by omega)
      have s2 := h.step (t+q) (-(d:Int)-1) (by omega)
      have p1 := ih.2 (t+1) (by omega) (by omega)
      have p2 := ih.2 t h1 (by omega)
      have p3 := ih.1 t h1 (by omega) (by omega)
      rw [show t+1+q = t+q+1 by omega, s1, s2, p2, show -(d:Int)-1+1 = -(d:Int) by omega, p3] at p1
      revert p1
      cases x (t+q) (-(d:Int)-1-1) <;> cases x t (-(d:Int)-1-1) <;>
        cases G (-(d:Int)-1) (x t (-(d:Int)-1)) (x t (-(d:Int))) <;> simp
  -- white, from depth T + q back to the centre
  have back : ∀ n d : Nat, n + d = T + q → (∀ t, T ≤ t → t + d < E + 1 → t < E → x t (-(d:Int)) = false) ∧
      (∀ t, T ≤ t → t + d < E → x t (-(d:Int)-1) = false) := by
    intro n
    induction n with
    | zero =>
      intro d hd
      refine ⟨fun t h1 h2 h3 => ?_, fun t h1 h2 => ?_⟩
      · exact fill (c := fun t => x t (-(d:Int))) (E := min E (E+1-d)) hq (fun t a b => (per d).1 t a (by omega) (by omega))
          (fun t _ b _ => h.cone t _ (by omega)) t h1 (by omega)
      · exact fill (c := fun t => x t (-(d:Int)-1)) (E := E-d) hq (fun t a b => (per d).2 t a (by omega))
          (fun t _ b _ => h.cone t _ (by omega)) t h1 (by omega)
    | succ n ih =>
      intro d hd
      have w := ih (d+1) (by omega)
      have e : -((d+1:Nat):Int) = -(d:Int)-1 := by omega
      rw [e] at w
      refine ⟨fun t h1 h2 h3 => ?_, fun t h1 h2 => w.1 t h1 (by omega) (by omega)⟩
      refine fill (c := fun t => x t (-(d:Int))) (E := min E (E+1-d)) hq (fun t a b => (per d).1 t a (by omega) (by omega))
        (fun t h1 h2 _ => ?_) t h1 (by omega)
      have s := h.step t (-(d:Int)-1) (by omega)
      rw [w.1 (t+1) (by omega) (by omega) (by omega), w.1 t h1 (by omega) (by omega), w.2 t h1 (by omega), h.open_,
        show -(d:Int)-1+1 = -(d:Int) by omega] at s
      simpa using s.symm
  have z := back (T+q) 0 (by omega)
  intro t h1 h2
  exact ⟨by simpa using z.1 t h1 (by omega) h2, by simpa using z.2 t h1 (by omega)⟩

/-- the band as a mixture: Rule 30 from `-1-m` on, Rule 90 left of it -/
theorem Band.mix {m : Nat} (h : Band m x) (white : ∀ p, p < 0 → x 0 p = false) :
    Mix x fun p a b => if -1-(m:Int) ≤ p then a || b else b :=
  ⟨white, fun t p hp => by
    split
    · exact h.rule30 t p (by omega) (by omega)
    · exact h.west t p (by omega), fun p r => by split <;> rfl⟩

/-- Rule 30 at every cell left of the center is a mixture too -/
theorem mix_rule30 (rule : ∀ t p, p < 0 → x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1)))
    (white : ∀ p, p < 0 → x 0 p = false) : Mix x fun _ a b => a || b := ⟨white, rule, fun _ _ => rfl⟩

/-! ### The first ticks of Rule 30 -/

/-- the leftmost cell that can be black has a black right neighbor -/
theorem edge (rule : ∀ t p, x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1))) (white : ∀ p, p < 0 → x 0 p = false) {t : Nat} (ht : 0 < t)
    (b : x t (-(t:Int)) = true) : x t (-(t:Int)+1) = true := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
  have c := (mix_rule30 (fun t p _ => rule t p) white).cone s
  rw [rule, c _ (by omega), c _ (by omega), show -((s+1:Nat):Int)+1 = -(s:Int) by omega] at b
  rw [rule, c _ (by omega), show -((s+1:Nat):Int)+1 = -(s:Int) by omega, show x s (-(s:Int)) = true by simpa using b]; rfl

/-- the row `r`, run with Rule 30 from cell `-1-m` on. Left of it any rule `e`, which may depend on the tick and the place. -/
def runOut (m : Nat) (e : Nat → Int → Bool → Bool → Bool → Bool) (r : Int → Bool) : Nat → Int → Bool
  | 0, p => r p
  | t+1, p => if -1-(m:Int) ≤ p then xor (runOut m e r t (p-1)) (runOut m e r t p || runOut m e r t (p+1))
      else e t p (runOut m e r t (p-1)) (runOut m e r t p) (runOut m e r t (p+1))

/-- What an outer rule has to share with Rule 30, for a white left cell only: a white cell takes the color of its right neighbor, and `white, black, black`
gives black. Nothing is asked for a black left cell. Rule 90 is of this kind, and so is "copy the right neighbor". -/
structure Outer (e : Nat → Int → Bool → Bool → Bool → Bool) : Prop where
  takes : ∀ t p r, e t p false false r = r
  keeps : ∀ t p, e t p false true true = true

/-- the row `r`, run with Rule 30 from cell `-1-m` on and Rule 90 left of it -/
def run (m : Nat) : (Int → Bool) → Nat → Int → Bool := runOut m fun _ _ a _ b => xor a b

theorem run_band (m : Nat) (r : Int → Bool) : Band m (run m r) where
  west t p hp := by unfold run; rw [runOut, ite_eq_right (by omega)]
  rule30 t p hp _ := by unfold run; rw [runOut, ite_eq_left hp]

theorem outer_rule90 : Outer fun _ _ a _ b => xor a b := ⟨fun _ _ r => by cases r <;> rfl, fun _ _ => rfl⟩
theorem outer_rule30 : Outer fun _ _ a b c => xor a (b || c) := ⟨fun _ _ r => by cases r <;> rfl, fun _ _ => rfl⟩
/-- a wire: every cell copies its right neighbor, and nothing ever comes back from the left -/
theorem outer_copy : Outer fun _ _ _ _ b => b := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- **The outer rule does not matter up to tick `p + 2m + 5`.** Rule 30 and `runOut m e` from the same row agree at cell `p` up to that tick, for every
outer rule `e`. What is left of cell `-1-m` needs `m + 3` ticks to differ, and the difference moves right by one cell in a tick. -/
theorem same_outer (m : Nat) {e : Nat → Int → Bool → Bool → Bool → Bool} (o : Outer e) (rule : ∀ t p, x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1)))
    (white : ∀ p, p < 0 → x 0 p = false) : ∀ (t : Nat) (p : Int), (t ≤ m+3 ∨ (t:Int) ≤ p+2*m+5) → runOut m e (x 0) t p = x t p
  | 0, _, _ => rfl
  | t+1, p, h => by
    have ih := same_outer m o rule white t
    have cone := (mix_rule30 (fun t p _ => rule t p) white).cone t
    rw [runOut, rule]
    split
    · rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    · rw [ih _ (by omega), ih _ (by omega), ih _ (by omega), cone (p-1) (by omega)]
      cases c : x t p
      · rw [o.takes]; simp
      · have in_cone : -(t:Int) ≤ p := Int.not_lt.mp fun l => by rw [cone p l] at c; cases c
        obtain rfl : p = -(t:Int) := by omega
        rw [edge rule white (by omega) c, o.keeps]; rfl

/-- **Rule 30 and `Band m` from the same row agree at cell `p` up to tick `p + 2m + 5`.** -/
theorem same (m : Nat) (rule : ∀ t p, x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1))) (white : ∀ p, p < 0 → x 0 p = false)
    (t : Nat) (p : Int) (h : t ≤ m+3 ∨ (t:Int) ≤ p+2*m+5) : run m (x 0) t p = x t p :=
  same_outer m outer_rule90 rule white t p h

/-- **From an early deadline to Rule 30.** Let `c` be any sequence of colors. If for some `m` no `Band m`, with Rule 30 at every cell from `-1-m` on and a white left
half, has the center `c` on the ticks `T ≤ t ≤ 2m + 5`, then no Rule 30 row with a white left half has the center `c` from tick `T` on. -/
theorem rule30_of_deadline {c : Nat → Bool} {T m : Nat}
    (deadline : ∀ y : Nat → Int → Bool, Band m y → (∀ t p, -1-(m:Int) ≤ p → y (t+1) p = xor (y t (p-1)) (y t p || y t (p+1))) →
      (∀ p, p < 0 → y 0 p = false) → ¬ ∀ t, T ≤ t → t ≤ 2*m+5 → y t 0 = c t)
    (rule : ∀ t p, x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1))) (white : ∀ p, p < 0 → x 0 p = false) : ¬ ∀ t, T ≤ t → x t 0 = c t :=
  fun h => deadline (run m (x 0)) (run_band m _) (fun t p hp => by unfold run; rw [runOut, ite_eq_left hp]) white fun t ht hm => by
    rw [same m rule white t 0 (Or.inr (by omega))]; exact h t ht

/-- some row with a white left half has the center `c` on the ticks `T ≤ t ≤ E`, with the outer rule `e` left of cell `-1-m` -/
def Fits (m : Nat) (e : Nat → Int → Bool → Bool → Bool → Bool) (c : Nat → Bool) (T E : Nat) : Prop :=
  ∃ r : Int → Bool, (∀ p, p < 0 → r p = false) ∧ ∀ t, T ≤ t → t ≤ E → runOut m e r t 0 = c t

/-- **Up to tick `2m + 5` the machine with any outer rule is Rule 30**, as far as the center goes. -/
theorem fits_iff {m : Nat} {e : Nat → Int → Bool → Bool → Bool → Bool} (o : Outer e) (c : Nat → Bool) {T E : Nat} (hE : E ≤ 2*m+5) :
    Fits m e c T E ↔ ∃ r : Int → Bool, (∀ p, p < 0 → r p = false) ∧ ∀ t, T ≤ t → t ≤ E → evol r t 0 = c t := by
  have eq : ∀ r : Int → Bool, (∀ p, p < 0 → r p = false) → ∀ t, t ≤ E → runOut m e r t 0 = evol r t 0 := fun r w t h =>
    same_outer (x := evol r) m o (fun _ _ => rfl) w t 0 (Or.inr (by omega))
  exact ⟨fun ⟨r, w, h⟩ => ⟨r, w, fun t a b => by rw [← eq r w t b]; exact h t a b⟩,
    fun ⟨r, w, h⟩ => ⟨r, w, fun t a b => by rw [eq r w t b]; exact h t a b⟩⟩

/-- after `t` ticks a cell depends on the cells at distance at most `t` only -/
theorem evol_near {x y : Int → Bool} : ∀ (t : Nat) (p : Int), (∀ i, p-t ≤ i → i ≤ p+t → x i = y i) → evol x t p = evol y t p
  | 0, p, h => h p (by omega) (by omega)
  | t+1, p, h => by
    show Rule30Jen.rule _ _ _ = Rule30Jen.rule _ _ _
    rw [evol_near t (p-1) fun i _ _ => h i (by omega) (by omega), evol_near t p fun i _ _ => h i (by omega) (by omega),
      evol_near t (p+1) fun i _ _ => h i (by omega) (by omega)]

/-- Rows with a white left half that keep to `c` for any finite time have a limit that keeps to `c` forever. -/
theorem forever {c : Nat → Bool} {T : Nat}
    (h : ∀ E, ∃ r : Int → Bool, (∀ p, p < 0 → r p = false) ∧ ∀ t, T ≤ t → t ≤ E → evol r t 0 = c t) :
    ∃ r : Int → Bool, (∀ p, p < 0 → r p = false) ∧ ∀ t, T ≤ t → evol r t 0 = c t := by
  have ⟨r, hr⟩ := Classical.axiomOfChoice h
  have ⟨y, hy⟩ := Rule30BinaryLimits.limit_prefix fun i j => r i j
  refine ⟨fun p => if p < 0 then false else y p.toNat, fun p hp => ite_eq_left hp, fun t ht => ?_⟩
  obtain ⟨i, hi, e⟩ := hy (t+1) t
  rw [← (hr i).2 t ht hi]
  refine evol_near t 0 fun p _ hp => ?_
  by_cases n : p < 0
  · rw [ite_eq_left n, (hr i).1 p n]
  · rw [ite_eq_right n, ← e p.toNat (by omega), show ((p.toNat : Nat) : Int) = p by omega]

/-- **Barrier.** The bridge `rule30_of_deadline` needs, for some `m`, that `c` breaks by tick `2m + 5` in the machine. With any outer rule, this holds if and only
if no Rule 30 row with a white left half has the center `c` from tick `T` on. That is the conclusion of the bridge. So the bridge only restates its goal, and Rule 90
gives no advantage over a wire here. -/
theorem barrier {e : Nat → Int → Bool → Bool → Bool → Bool} (o : Outer e) (c : Nat → Bool) (T : Nat) :
    (∃ m, ¬ Fits m e c T (2*m+5)) ↔ ¬ ∃ r : Int → Bool, (∀ p, p < 0 → r p = false) ∧ ∀ t, T ≤ t → evol r t 0 = c t := by
  refine ⟨fun ⟨m, h⟩ ⟨r, w, g⟩ => h ((fits_iff o c (Nat.le_refl _)).2 ⟨r, w, fun t a _ => g t a⟩), fun h => ?_⟩
  refine Classical.byContradiction fun n => h (forever fun E => ?_)
  obtain ⟨r, w, g⟩ := (fits_iff o c (Nat.le_refl _)).1 (Classical.byContradiction fun k => n ⟨E, k⟩)
  exact ⟨r, w, fun t a b => g t a (by omega)⟩

/-- The bound is exact: from a single black cell, the centers of Rule 30 (here `Band 9`) and `Band 0` differ at tick `6`, those of `Band 1` at tick `8`. -/
example : run 9 (fun p => p == 0) 6 0 ≠ run 0 (fun p => p == 0) 6 0 ∧ run 9 (fun p => p == 0) 8 0 ≠ run 1 (fun p => p == 0) 8 0 := by decide +kernel

/-! ### Repeating forever -/

/-- if a row is white up to the center, so was the row before it -/
theorem Mix.before (h : Mix x G) {t : Nat} (w : ∀ p, p ≤ 0 → x (t+1) p = false) : ∀ p, p ≤ 0 → x t p = false := by
  have z : ∀ n : Nat, (-(t:Int)-2+n ≤ 0 → x t (-(t:Int)-2+n) = false) ∧ (-(t:Int)-1+n ≤ 0 → x t (-(t:Int)-1+n) = false) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => h.cone t _ (by omega), fun _ => h.cone t _ (by omega)⟩
    | succ n ih =>
      have e : -(t:Int)-2+((n+1:Nat):Int) = -(t:Int)-1+n := by omega
      rw [e]
      refine ⟨ih.2, fun hn => ?_⟩
      have s := h.step t (-(t:Int)-1+n) (by omega)
      rw [w _ (by omega), show -(t:Int)-1+n-1 = -(t:Int)-2+n by omega, ih.1 (by omega), ih.2 (by omega), h.open_,
        show -(t:Int)-1+n+1 = -(t:Int)-1+((n+1:Nat):Int) by omega] at s
      simpa using s.symm
  intro p hp
  by_cases c : p < -(t:Int)
  · exact h.cone t p c
  · have := (z (p+t+1).toNat).2
    rw [show -(t:Int)-1+((p+t+1).toNat:Int) = p by omega] at this
    exact this hp

variable {P T : Nat}

/-- **If the center and its left neighbor have a common period from some tick on, both are white at every tick.** -/
theorem pair (h : Mix x G) (hp : 0 < P) (cper : ∀ t, T ≤ t → x (t+P) 0 = x t 0)
    (aper : ∀ t, T ≤ t → x (t+P) (-1) = x t (-1)) : ∀ t, x t 0 = false ∧ x t (-1) = false := by
  have late : ∀ t, T ≤ t → x t 0 = false ∧ x t (-1) = false := fun t ht =>
    deadline h (E := 2*T + 2*P + t + 1) hp (by omega) (fun s a _ => cper s a) (fun s a _ => aper s a) t ht (by omega)
  have row : ∀ d : Nat, ∀ t, T ≤ t → x t (-(d:Int)) = false ∧ x t (-(d:Int)-1) = false := by
    intro d
    induction d with
    | zero => simpa using late
    | succ d ih =>
      intro t ht
      have s := h.step t (-(d:Int)-1) (by omega)
      rw [(ih (t+1) (by omega)).2, (ih t ht).2, h.open_, show -(d:Int)-1+1 = -(d:Int) by omega, (ih t ht).1] at s
      rw [show -((d+1:Nat):Int) = -(d:Int)-1 by omega]
      exact ⟨(ih t ht).2, by simpa using s.symm⟩
  have full : ∀ n t, T ≤ t + n → ∀ p, p ≤ 0 → x t p = false := by
    intro n
    induction n with
    | zero =>
      intro t ht p hp
      have := (row (-p).toNat t (by omega)).1
      rwa [show -((-p).toNat:Int) = p by omega] at this
    | succ n ih => exact fun t ht => h.before (ih (t+1) (by omega))
  exact fun t => ⟨full T t (by omega) 0 (by omega), full T t (by omega) (-1) (by omega)⟩

/-- **A center that has one color from some tick on is white at every tick.** -/
theorem constant (h : Mix x G) (zero : ∀ t, x (t+1) 0 = xor (x t (-1)) (x t 0 || x t 1))
    (one : ∀ t, x (t+1) 1 = xor (x t 0) (x t 1 || x t 2)) (v : Bool) (hc : ∀ t, T ≤ t → x t 0 = v) : ∀ t, x t 0 = false := by
  have a : ∀ t, T ≤ t → x t (-1) = xor v (v || x t 1) := by
    intro t ht
    have e := zero t
    rw [hc t ht, hc _ (by omega)] at e
    revert e
    cases v <;> cases x t (-1) <;> cases x t 1 <;> simp
  suffices ∃ U, T ≤ U ∧ ∀ t, U ≤ t → x (t+1) (-1) = x t (-1) by
    obtain ⟨U,g,p⟩ := this
    exact fun t => (pair h (P := 1) (T := U) (by decide)
      (fun i hi => by rw [hc i (by omega), hc _ (by omega)]) p t).1
  cases v with
  | true => exact ⟨T, Nat.le_refl _, fun t ht => by rw [a t ht, a _ (by omega)]; rfl⟩
  | false =>
    by_cases b : ∃ s, T ≤ s ∧ x s 1 = true
    · obtain ⟨s,hs,on⟩ := b
      have y : ∀ i, x (s+i) 1 = true := by
        intro i
        induction i with
        | zero => exact on
        | succ i ih =>
          rw [← Nat.add_assoc, one, hc _ (by omega), ih]; rfl
      have yy : ∀ t, s ≤ t → x t 1 = true := fun t ht => by
        simpa [Nat.add_sub_of_le ht] using y (t-s)
      exact ⟨s,hs, fun t ht => by rw [a t (by omega), a _ (by omega), yy t ht, yy _ (by omega)]⟩
    · have y : ∀ t, T ≤ t → x t 1 = false :=
        fun t ht => Bool.eq_false_iff.2 fun e => b ⟨t,ht,e⟩
      exact ⟨T,Nat.le_refl _, fun t ht => by rw [a t ht, a _ (by omega), y t ht, y _ (by omega)]⟩

/-- `constant` for the band -/
theorem Band.constant {m : Nat} (h : Band m x) (white : ∀ p, p < 0 → x 0 p = false) (v : Bool) (hc : ∀ t, T ≤ t → x t 0 = v) :
    ∀ t, x t 0 = false :=
  Rule30LeftBand.constant (h.mix white) (fun t => h.rule30 t 0 (by omega) (by omega)) (fun t => h.rule30 t 1 (by omega) (by omega)) v hc

/-- a period from tick `T` on, used `n` times -/
theorem repeats {f : Nat → Bool} (h : ∀ t, T ≤ t → f (t+P) = f t)
    (t : Nat) (ht : T ≤ t) (n : Nat) : f (t+P*n) = f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]

/-- **Beside a repeating center that is not always white, the signal "center or right neighbor black" has no period.** -/
theorem masked (h : Mix x G) (zero : ∀ t, x (t+1) 0 = xor (x t (-1)) (x t 0 || x t 1))
    (hp : 0 < P) (cper : ∀ t, T ≤ t → x (t+P) 0 = x t 0)
    {Q : Nat} (hq : 0 < Q)
    (answers : ∀ t, T ≤ t → (x (t+Q) 0 || x (t+Q) 1) = (x t 0 || x t 1)) :
    ∀ t, x t 0 = false := by
  have c : ∀ t, T ≤ t → x (t+P*Q) 0 = x t 0 :=
    fun t ht => repeats (f:=fun s => x s 0) cper t ht Q
  have a : ∀ t, x t (-1) = xor (x (t+1) 0) (x t 0 || x t 1) := by
    intro t
    rw [zero]
    cases x t (-1) <;> cases x t 0 <;> cases x t 1 <;> rfl
  have ap : ∀ t, T ≤ t → x (t+P*Q) (-1) = x t (-1) := by
    intro t ht
    have e := repeats (f:=fun s => x s 0 || x s 1) answers t ht P
    rw [a, a t, show t+P*Q+1=t+1+P*Q by omega, c _ (by omega), Nat.mul_comm P Q, e]
  exact fun t => (pair h (Nat.mul_pos hp hq) c ap t).1

/-- true Rule 30 left of the center, Rule 30 at the center: the masked form for every row that is white left of the center -/
example (rule : ∀ t p, x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1))) (white : ∀ p, p < 0 → x 0 p = false) (hp : 0 < P)
    (cper : ∀ t, T ≤ t → x (t+P) 0 = x t 0) (answers : ∀ t, T ≤ t → (x (t+P) 0 || x (t+P) 1) = (x t 0 || x t 1)) : ∀ t, x t 0 = false :=
  masked (mix_rule30 (fun t p _ => rule t p) white) (fun t => rule t 0) hp cper hp answers

/-- **Strip trees beside every mixture.** With Rule 30 at the center and right of it, and a black cell at the start, a word excluded by strip trees does not repeat
at the center. -/
theorem Mix.excluded (h : Mix x G) (east : ∀ t p, 0 ≤ p → x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1))) (black : ∃ p, x 0 p = true)
    {w : List Bool} (e : Rule30StripTrees.Excluded w) : ¬ Rule30StripTrees.Repeats x 0 w := by
  obtain ⟨p, hp⟩ := black
  have least : ∀ n : Nat, x 0 n = true → ∃ l : Nat, x 0 l = true ∧ ∀ k : Nat, k < l → x 0 k = false := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro b
      by_cases c : ∃ k, k < n ∧ x 0 (k : Nat) = true
      · obtain ⟨k, hk, d⟩ := c; exact ih k hk d
      · exact ⟨n, b, fun k hk => Bool.eq_false_iff.2 fun d => c ⟨k, hk, d⟩⟩
  have pos : 0 ≤ p := Int.not_lt.mp fun l => by rw [h.start p l] at hp; cases hp
  obtain ⟨l, b, w'⟩ := least p.toNat (by rwa [show ((p.toNat : Nat) : Int) = p by omega])
  refine e (lo := l) ⟨b, fun q hq => ?_, h.step, h.open_, east⟩
  by_cases n : q < 0
  · exact h.start q n
  · have := w' q.toNat (by omega); rwa [show ((q.toNat : Nat) : Int) = q by omega] at this

end Ruliology.CellularAutomata.Rule30LeftBand
