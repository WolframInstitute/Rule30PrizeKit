module

public import Ruliology.CellularAutomata.Rule30EpisodeDoublings
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding

/-!
# Rule 30: few color changes force a short period, in every column

Let column `i` of a configuration with a leftmost black cell have period `P` from some time on.

* `every_column_changes`: with at most `R` color changes per period, `P ≤ (R + 1) * 2^(6R + 35)`.
* `every_column_black`: with at most `K` black cells per period, `P ≤ (2K + 1) * 2^(12K + 35)`.

`Rule30MarkedPeriods` (Dusty Galindo) has `2^(76R + 81)` and `2^(79K + 81)` for the center of the single
black cell, and the frame of the proof is the one used there: a wide black slab has spatially periodic
ancestors, the changes of the column bound their period, and a white cell east of every black one bounds the
period in time. Two steps differ. A color change costs at most three doublings, whatever the lengths of the
runs (`Rule30EpisodeDoublings`). And the walk back over one period pays for each change once: a slab priced for
`j` changes has `j` changes shortly before it, and the walk jumps over them.

`SelfShielded` and `Capture` restate lemmas of `Rule30BlackRuns` and `Rule30ArbitraryWhitePadding` for an
arbitrary configuration `x` in place of the single black cell.

Contributed by Mateus Felipe da Silveira Vieira with Claude (Anthropic) as Rule 30 Prize submission R30-20261227-f17e26.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30ColumnPeriods

open Rule30Jen (rule)
open Rule30Realization (evol)

variable {x : Int → Bool}

/-- Column 0. -/
def col (x : Int → Bool) (t : Nat) : Bool := evol x t 0
def bc (x : Int → Bool) (n : Nat) : Nat := ((List.range n).filter fun t => col x t).length

local notation "cell" => evol x
local notation "center" => col x
local notation "blackCount" => bc x

theorem black_shield (m : Int) (j t : Nat) (h : ∀ s, s < 9 * j → cell (t + s) m = true) :
    ∀ i : Nat, 1 ≤ i → i ≤ j →
      cell (t + 9 * j) (m + 2 * (i : Int) - 1) = false ∧ cell (t + 9 * j) (m + 2 * (i : Int)) = true :=
  Rule30FiniteBlackRuns.black_shield x m j t h

theorem cone_agree (t0 t1 n : Nat) (hdrv : ∀ s, cell (t0 + s) 0 = cell (t1 + s) 0)
    (hrow : ∀ p : Int, 1 ≤ p → p ≤ n → cell t0 p = cell t1 p) :
    ∀ s : Nat, ∀ p : Int, 1 ≤ p → p + s ≤ n → cell (t0 + s) p = cell (t1 + s) p
  | 0, p, h1, h2 => by simpa using hrow p h1 (by omega)
  | s + 1, p, h1, h2 => by
    show rule (cell (t0 + s) (p - 1)) (cell (t0 + s) p) (cell (t0 + s) (p + 1)) =
      rule (cell (t1 + s) (p - 1)) (cell (t1 + s) p) (cell (t1 + s) (p + 1))
    have hl : cell (t0 + s) (p - 1) = cell (t1 + s) (p - 1) := by
      by_cases hp : p = 1
      · rw [show p - 1 = 0 by omega]; exact hdrv s
      · exact cone_agree t0 t1 n hdrv hrow s (p - 1) (by omega) (by omega)
    rw [hl, cone_agree t0 t1 n hdrv hrow s p h1 (by omega),
      cone_agree t0 t1 n hdrv hrow s (p + 1) (by omega) (by omega)]

/-- During a white run of the center column, a black cell in column 1 stays black. -/
theorem black_stays (a n : Nat) (hc : ∀ i, i < n → cell (a + i) 0 = false) (h1 : cell a 1 = true) :
    ∀ i, i ≤ n → cell (a + i) 1 = true
  | 0, _ => by simpa using h1
  | i + 1, hi => by
    have ih := black_stays a n hc h1 i (by omega)
    show rule (cell (a + i) (1 - 1)) (cell (a + i) 1) (cell (a + i) (1 + 1)) = true
    rw [show (1 : Int) - 1 = 0 by rfl, hc i (by omega), ih]
    rfl

/-! ### Long black runs, any column -/

namespace SelfShielded

variable (x) in
/-- Columns `m + 1, …, m + 2 j` read `(white black)^j` at time `t`. -/
def WBAtX (t : Nat) (m : Int) (j : Nat) : Prop :=
  ∀ i : Nat, 1 ≤ i → i ≤ j →
    cell t (m + 2 * (i : Int) - 1) = false ∧ cell t (m + 2 * (i : Int)) = true

local notation "WBAt" => WBAtX x

/-- Lemma A* (`black_shield`) in the form of `WBAt`. -/
theorem wbAt_of_black_shield (m : Int) (j t : Nat) (h : ∀ s, s < 9 * j → cell (t + s) m = true) :
    WBAt (t + 9 * j) m j :=
  black_shield m j t h

/-- One step from `WBAt t m (j + 1)` with `cell t m = false`: columns `m + 1` and `m + 2` become
`true`, while columns `m + 3, …, m + 2 (j + 1)` still read `(white black)^j`. -/
theorem wbAt_step1 (t : Nat) (m : Int) (j : Nat) (hm : cell t m = false)
    (h : WBAt t m (j + 1)) :
    cell (t + 1) (m + 1) = true ∧
    cell (t + 1) (m + 2) = true ∧
    WBAt (t + 1) (m + 2) j := by
  have h1 := h 1 (by omega) (by omega)
  have hm1 : cell t (m + 1) = false := by
    rw [show m + 1 = m + 2 * ((1 : Nat) : Int) - 1 by omega]; exact h1.1
  have hm2 : cell t (m + 2) = true := by
    rw [show m + 2 = m + 2 * ((1 : Nat) : Int) by omega]; exact h1.2
  refine ⟨?_, ?_, fun i hi1 hij => ⟨?_, ?_⟩⟩
  · show rule (cell t (m + 1 - 1)) (cell t (m + 1)) (cell t (m + 1 + 1)) = true
    rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega, hm, hm1, hm2]
    rfl
  · show rule (cell t (m + 2 - 1)) (cell t (m + 2)) (cell t (m + 2 + 1)) = true
    rw [show m + 2 - 1 = m + 1 by omega, hm1, hm2]
    rfl
  · have hi := h i hi1 (by omega)
    have hi' := h (i + 1) (by omega) (by omega)
    show rule (cell t (m + 2 + 2 * (i : Int) - 1 - 1))
        (cell t (m + 2 + 2 * (i : Int) - 1))
        (cell t (m + 2 + 2 * (i : Int) - 1 + 1)) = false
    rw [show m + 2 + 2 * (i : Int) - 1 - 1 = m + 2 * (i : Int) by omega,
      show m + 2 + 2 * (i : Int) - 1 = m + 2 * ((i + 1 : Nat) : Int) - 1 by omega,
      show m + 2 * ((i + 1 : Nat) : Int) - 1 + 1 = m + 2 * ((i + 1 : Nat) : Int) by omega,
      hi.2, hi'.1, hi'.2]
    rfl
  · have hi' := h (i + 1) (by omega) (by omega)
    show rule (cell t (m + 2 + 2 * (i : Int) - 1))
        (cell t (m + 2 + 2 * (i : Int)))
        (cell t (m + 2 + 2 * (i : Int) + 1)) = true
    rw [show m + 2 + 2 * (i : Int) - 1 = m + 2 * ((i + 1 : Nat) : Int) - 1 by omega,
      show m + 2 + 2 * (i : Int) = m + 2 * ((i + 1 : Nat) : Int) by omega,
      hi'.1, hi'.2]
    rfl

/-- **Two-step self-shielding shift.** If `cell t m = false` and `WBAt t m (j + 1)`, then two steps
later at column `m + 2` we have `cell (t + 2) (m + 2) = false` and `WBAt (t + 2) (m + 2) j`. -/
theorem wbAt_step2 (t : Nat) (m : Int) (j : Nat) (hm : cell t m = false)
    (h : WBAt t m (j + 1)) :
    cell (t + 2) (m + 2) = false ∧ WBAt (t + 2) (m + 2) j := by
  obtain ⟨c1, c2, hwb1⟩ := wbAt_step1 t m j hm h
  refine ⟨?_, fun i hi1 hij => ⟨?_, ?_⟩⟩
  · show rule (cell (t + 1) (m + 2 - 1)) (cell (t + 1) (m + 2)) (cell (t + 1) (m + 2 + 1)) = false
    rw [show m + 2 - 1 = m + 1 by omega, c1, c2]
    rfl
  · have hi := hwb1 i hi1 hij
    have hleft : cell (t + 1) (m + 2 + 2 * (i : Int) - 1 - 1) = true := by
      by_cases hi0 : i = 1
      · subst hi0
        rw [show m + 2 + 2 * ((1 : Nat) : Int) - 1 - 1 = m + 2 by omega]
        exact c2
      · have hprev := hwb1 (i - 1) (by omega) (by omega)
        rw [show m + 2 + 2 * (i : Int) - 1 - 1 = m + 2 + 2 * ((i - 1 : Nat) : Int) by omega]
        exact hprev.2
    show rule (cell (t + 1) (m + 2 + 2 * (i : Int) - 1 - 1))
        (cell (t + 1) (m + 2 + 2 * (i : Int) - 1))
        (cell (t + 1) (m + 2 + 2 * (i : Int) - 1 + 1)) = false
    rw [hleft, hi.1, show m + 2 + 2 * (i : Int) - 1 + 1 = m + 2 + 2 * (i : Int) by omega, hi.2]
    rfl
  · have hi := hwb1 i hi1 hij
    show rule (cell (t + 1) (m + 2 + 2 * (i : Int) - 1))
        (cell (t + 1) (m + 2 + 2 * (i : Int)))
        (cell (t + 1) (m + 2 + 2 * (i : Int) + 1)) = true
    rw [hi.1, hi.2]
    rfl

/-- **Rightmost column of `(white black)^j` stays black for `2 j` steps, then turns white.** -/
theorem wbAt_right_wall : ∀ (j t : Nat) (m : Int), cell t m = false → WBAt t m j →
    (∀ s, s < 2 * j → cell (t + s) (m + 2 * (j : Int)) = true) ∧
    cell (t + 2 * j) (m + 2 * (j : Int)) = false
  | 0, t, m, hm, _ => ⟨fun _ hs => by omega, by simpa using hm⟩
  | j + 1, t, m, hm, h => by
    obtain ⟨hm2, hwb2⟩ := wbAt_step2 t m j hm h
    obtain ⟨ih_wall, ih_end⟩ := wbAt_right_wall j (t + 2) (m + 2) hm2 hwb2
    have htop0 : cell t (m + 2 * ((j + 1 : Nat) : Int)) = true :=
      (h (j + 1) (by omega) (by omega)).2
    have htop1 : cell (t + 1) (m + 2 * ((j + 1 : Nat) : Int)) = true := by
      by_cases hj : j = 0
      · subst hj
        have c2 := (wbAt_step1 t m 0 hm h).2.1
        simpa using c2
      · have hw1 := ((wbAt_step1 t m j hm h).2.2 j (by omega) (by omega)).2
        rwa [show m + 2 + 2 * (j : Int) = m + 2 * ((j + 1 : Nat) : Int) by omega] at hw1
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases s with _ | _ | s'
      · simpa using htop0
      · exact htop1
      · have := ih_wall s' (by omega)
        rwa [show t + 2 + s' = t + (s' + 2) by omega,
          show m + 2 + 2 * (j : Int) = m + 2 * ((j + 1 : Nat) : Int) by omega] at this
    · rwa [show t + 2 + 2 * j = t + 2 * (j + 1) by omega,
        show m + 2 + 2 * (j : Int) = m + 2 * ((j + 1 : Nat) : Int) by omega] at ih_end

/-! #### Box agreement and the `4 j`-step horizon -/

/-- Agreement inside a box `[m + 1, m + W]` whose right boundary `m + W` stays `true` at steps
`< s` and agrees at step `s`. -/
theorem box_agree (t0 t1 : Nat) (m : Int) (W : Nat)
    (hdrv : ∀ s, cell (t0 + s) m = cell (t1 + s) m)
    (hinit : ∀ p : Int, m + 1 ≤ p → p ≤ m + (W : Int) → cell t0 p = cell t1 p) :
    ∀ s : Nat, (∀ q : Int, q = m + (W : Int) →
      (∀ s', s' < s → cell (t0 + s') q = true ∧ cell (t1 + s') q = true) ∧
      cell (t0 + s) q = cell (t1 + s) q) →
      ∀ p : Int, m + 1 ≤ p → p ≤ m + (W : Int) → cell (t0 + s) p = cell (t1 + s) p
  | 0, _, p, hp1, hp2 => by simpa using hinit p hp1 hp2
  | s + 1, hq, p, hp1, hp2 => by
    by_cases hpW : p = m + (W : Int)
    · exact (hq p hpW).2
    · have ih := box_agree t0 t1 m W hdrv hinit s (fun q hqW =>
        ⟨fun s' hs' => (hq q hqW).1 s' (by omega),
         by
           have hw := (hq q hqW).1 s (by omega)
           rw [hw.1, hw.2]⟩)
      have hleft : cell (t0 + s) (p - 1) = cell (t1 + s) (p - 1) := by
        by_cases hpm : p - 1 = m
        · rw [hpm]; exact hdrv s
        · exact ih (p - 1) (by omega) (by omega)
      have hmid : cell (t0 + s) p = cell (t1 + s) p := ih p hp1 (by omega)
      have hright : cell (t0 + s) (p + 1) = cell (t1 + s) (p + 1) :=
        ih (p + 1) (by omega) (by omega)
      show cell (t0 + s + 1) p = cell (t1 + s + 1) p
      show rule (cell (t0 + s) (p - 1)) (cell (t0 + s) p) (cell (t0 + s) (p + 1)) =
        rule (cell (t1 + s) (p - 1)) (cell (t1 + s) p) (cell (t1 + s) (p + 1))
      rw [hleft, hmid, hright]

/-- Shrinking light-cone agreement on `[m + 1, m + W - s']` driven by column `m`. -/
theorem cone_agree_gen (a0 a1 : Nat) (m : Int) (W : Nat)
    (hdrv : ∀ s', cell (a0 + s') m = cell (a1 + s') m)
    (hrow : ∀ p : Int, m + 1 ≤ p → p ≤ m + (W : Int) → cell a0 p = cell a1 p) :
    ∀ s' : Nat, ∀ p : Int, m + 1 ≤ p → p + s' ≤ m + (W : Int) →
      cell (a0 + s') p = cell (a1 + s') p
  | 0, p, hp1, hp2 => by simpa using hrow p hp1 (by omega)
  | s' + 1, p, hp1, hp2 => by
    have ih := cone_agree_gen a0 a1 m W hdrv hrow s'
    have hleft : cell (a0 + s') (p - 1) = cell (a1 + s') (p - 1) := by
      by_cases hpm : p - 1 = m
      · rw [hpm]; exact hdrv s'
      · exact ih (p - 1) (by omega) (by omega)
    have hmid := ih p hp1 (by omega)
    have hright := ih (p + 1) (by omega) (by omega)
    show cell (a0 + s' + 1) p = cell (a1 + s' + 1) p
    show rule (cell (a0 + s') (p - 1)) (cell (a0 + s') p) (cell (a0 + s') (p + 1)) =
      rule (cell (a1 + s') (p - 1)) (cell (a1 + s') p) (cell (a1 + s') (p + 1))
    rw [hleft, hmid, hright]

/-- **Four-fold horizon (`4 j` steps).** If `WBAt t0 m j` and `WBAt t1 m j` hold with
`cell t0 m = false`, `cell t1 m = false`, and column `m` has the same values from `t0` and `t1`,
then column `m + 1` agrees for `4 j` steps (`0 ≤ s < 4 j`). -/
theorem wbAt_agree_four (t0 t1 : Nat) (m : Int) (j : Nat)
    (hm0 : cell t0 m = false) (hm1 : cell t1 m = false)
    (hwb0 : WBAt t0 m j) (hwb1 : WBAt t1 m j)
    (hdrv : ∀ s, cell (t0 + s) m = cell (t1 + s) m) :
    ∀ s, s < 4 * j → cell (t0 + s) (m + 1) = cell (t1 + s) (m + 1) := by
  obtain ⟨wall0, end0⟩ := wbAt_right_wall j t0 m hm0 hwb0
  obtain ⟨wall1, end1⟩ := wbAt_right_wall j t1 m hm1 hwb1
  have hinit : ∀ p : Int, m + 1 ≤ p → p ≤ m + (2 * j : Nat) → cell t0 p = cell t1 p := by
    intro p hp1 hp2
    by_cases hpar : (p - m) % 2 = 0
    · have hi : p = m + 2 * ((((p - m) / 2).toNat : Nat) : Int) := by omega
      rw [hi, (hwb0 _ (by omega) (by omega)).2, (hwb1 _ (by omega) (by omega)).2]
    · have hi : p = m + 2 * ((((p - m + 1) / 2).toNat : Nat) : Int) - 1 := by omega
      rw [hi, (hwb0 _ (by omega) (by omega)).1, (hwb1 _ (by omega) (by omega)).1]
  have hbox : ∀ s, s ≤ 2 * j → ∀ p : Int, m + 1 ≤ p → p ≤ m + (2 * j : Nat) →
      cell (t0 + s) p = cell (t1 + s) p := by
    intro s hs
    apply box_agree t0 t1 m (2 * j) hdrv hinit
    intro q hq
    subst hq
    have hcast : m + ((2 * j : Nat) : Int) = m + 2 * (j : Int) := by omega
    rw [hcast]
    refine ⟨fun s' hs' => ⟨wall0 s' (by omega), wall1 s' (by omega)⟩, ?_⟩
    by_cases hs2 : s < 2 * j
    · rw [wall0 s hs2, wall1 s hs2]
    · have hseq : s = 2 * j := by omega
      subst hseq
      rw [end0, end1]
  have hcone := cone_agree_gen (t0 + 2 * j) (t1 + 2 * j) m (2 * j)
    (fun s' => by
      rw [show t0 + 2 * j + s' = t0 + (2 * j + s') by omega,
        show t1 + 2 * j + s' = t1 + (2 * j + s') by omega]
      exact hdrv (2 * j + s'))
    (hbox (2 * j) (Nat.le_refl _))
  intro s hs
  by_cases hs2 : s ≤ 2 * j
  · exact hbox s hs2 (m + 1) (by omega) (by omega)
  · have := hcone (s - 2 * j) (m + 1) (by omega) (by omega)
    rwa [show t0 + 2 * j + (s - 2 * j) = t0 + s by omega,
      show t1 + 2 * j + (s - 2 * j) = t1 + s by omega] at this

end SelfShielded

namespace Capture

/- Generic nearest-cell/white-run arguments extracted from the hash-pinned
public source. The literal-width black_step is generalized to arbitrary B.
Only the official kit and the independently frozen EarlyCases are imported. -/

/-! ### B. The jump law on actual cells -/

theorem cell_succ (t : Nat) (p : Int) :
    cell (t + 1) p = rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) := rfl

variable (x) in
/-- Some column among `1 … m` is black at time `t`. -/
def NearX (t m : Nat) : Prop := ∃ p : Nat, 1 ≤ p ∧ p ≤ m ∧ cell t p = true

local notation "Near" => NearX x

theorem near_min {t : Nat} : ∀ m, Near t m →
    ∃ p : Nat, 1 ≤ p ∧ p ≤ m ∧ cell t p = true ∧ ∀ q : Nat, 1 ≤ q → q < p → cell t q = false
  | 0, ⟨p, hp1, hp0, _⟩ => by omega
  | m + 1, ⟨p, hp1, hpm, hb⟩ => by
    rcases Classical.em (Near t m) with hn | hn
    · obtain ⟨p', h1, h2, h3, h4⟩ := near_min m hn
      exact ⟨p', h1, Nat.le_succ_of_le h2, h3, h4⟩
    · refine ⟨p, hp1, hpm, hb, fun q hq1 hq2 => ?_⟩
      cases hc : cell t q with
      | false => rfl
      | true => exact (hn ⟨q, hq1, by omega, hc⟩).elim

/-- White tick, first black cell at column `p ≥ 3`: it moves to column `p - 1`. -/
theorem white_step_far (t p : Nat) (_h0 : cell t 0 = false) (hp : 3 ≤ p)
    (hw : ∀ q : Nat, 1 ≤ q → q < p → cell t q = false) (hb : cell t p = true) :
    cell (t + 1) ((p - 1 : Nat) : Int) = true := by
  rw [cell_succ]
  have e1 : ((p - 1 : Nat) : Int) - 1 = ((p - 2 : Nat) : Int) := by omega
  have e2 : ((p - 1 : Nat) : Int) + 1 = (p : Int) := by omega
  rw [e1, e2, hw (p-2) (by omega) (by omega), hw (p-1) (by omega) (by omega), hb]
  rfl

/-- White tick with a black cell in columns `1, 2`: column `1` is black next. -/
theorem white_step_near (t : Nat) (h0 : cell t 0 = false) (h : cell t 1 = true ∨ cell t 2 = true) :
    cell (t + 1) 1 = true := by
  rw [cell_succ]
  have e : (1 : Int) - 1 = 0 := by omega
  rw [e, h0]
  rcases h with h | h
  · rw [h]; rfl
  · rw [show (1 : Int) + 1 = 2 by omega, h]; cases cell t 1 <;> rfl

theorem near_white_step {t m : Nat} (h0 : cell t 0 = false) (hm : 2 ≤ m) (h : Near t m) :
    Near (t + 1) (m - 1) := by
  obtain ⟨p, hp1, hpm, hb, hmin⟩ := near_min m h
  by_cases hp3 : 3 ≤ p
  · refine ⟨p - 1, by omega, by omega, ?_⟩
    exact white_step_far t p h0 hp3 hmin hb
  · refine ⟨1, Nat.le_refl 1, by omega, white_step_near t h0 ?_⟩
    have hp : p = 1 ∨ p = 2 := by omega
    rcases hp with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb

theorem near_white_run {t m : Nat} :
    ∀ n, n + 1 ≤ m → (∀ s, s < n → cell (t + s) 0 = false) → Near t m → Near (t + n) (m - n) := by
  intro n
  induction n with
  | zero => intro _ _ h; simpa using h
  | succ n ih =>
    intro hn hw h
    have h1 := ih (by omega) (fun s hs => hw s (by omega)) h
    have h2 := near_white_step (m := m - n) (hw n (by omega)) (by omega) h1
    rw [show t + (n + 1) = t + n + 1 by omega, show m - (n + 1) = m - n - 1 by omega]
    exact h2

theorem white_min {t : Nat} : ∀ m, (∃ p : Nat, 1 ≤ p ∧ p ≤ m ∧ cell t p = false) →
    ∃ p : Nat, 1 ≤ p ∧ p ≤ m ∧ cell t p = false ∧ ∀ q : Nat, 1 ≤ q → q < p → cell t q = true
  | 0, ⟨p, hp1, hp0, _⟩ => by omega
  | m + 1, ⟨p, hp1, hpm, hb⟩ => by
    rcases Classical.em (∃ p : Nat, 1 ≤ p ∧ p ≤ m ∧ cell t p = false) with hn | hn
    · obtain ⟨p', h1, h2, h3, h4⟩ := white_min m hn
      exact ⟨p', h1, Nat.le_succ_of_le h2, h3, h4⟩
    · refine ⟨p, hp1, hpm, hb, fun q hq1 hq2 => ?_⟩
      cases hc : cell t q with
      | true => rfl
      | false => exact (hn ⟨q, hq1, by omega, hc⟩).elim

/-- Black tick, columns `1 … B` not all black: the next row has a black cell within `(B + 1)`. -/
theorem black_step (t B : Nat) (h0 : cell t 0 = true)
    (h : ∃ p : Nat, 1 ≤ p ∧ p ≤ B ∧ cell t p = false) : Near (t + 1) (B + 1) := by
  obtain ⟨p, hp1, hp14, hpw, hmin⟩ := white_min B h
  have hleft : cell t ((p : Int) - 1) = true := by
    by_cases hp1' : p = 1
    · subst hp1'; simpa using h0
    · have : ((p : Int) - 1) = ((p - 1 : Nat) : Int) := by omega
      rw [this]; exact hmin (p - 1) (by omega) (by omega)
  have hstep : cell (t + 1) p = !cell t ((p : Int) + 1) := by
    rw [cell_succ, hleft, hpw]; cases cell t ((p : Int) + 1) <;> rfl
  cases hc : cell t ((p : Int) + 1) with
  | false => exact ⟨p, hp1, by omega, by rw [hstep, hc]; rfl⟩
  | true =>
    refine ⟨p + 1, by omega, by omega, ?_⟩
    rw [cell_succ, show ((p + 1 : Nat) : Int) - 1 = (p : Int) by omega,
      show ((p + 1 : Nat) : Int) = (p : Int) + 1 by omega, hpw, hc]
    cases cell t ((p : Int) + 1 + 1) <;> rfl

/-- A nearby black cell after a black tick reaches column 1 and remains black
through the closed endpoint of the following white center run. -/
theorem capture_after_black (t B L : Nat) (h0 : cell t 0 = true)
    (hwitness : ∃ p : Nat, 1 ≤ p ∧ p ≤ B ∧ cell t p = false)
    (hw : ∀ s, s < L → cell (t + 1 + s) 0 = false) (hBL : B ≤ L) :
    ∀ s, B ≤ s → s ≤ L → cell (t + 1 + s) 1 = true := by
  have hnear := black_step t B h0 hwitness
  have harr := near_white_run (t := t + 1) (m := B + 1) B (by omega)
    (fun s hs => hw s (by omega)) hnear
  obtain ⟨p, hp1, hpB, hp⟩ := harr
  have heq : p = 1 := by omega
  subst p
  have hblack : cell (t + 1 + B) 1 = true := hp
  have htail := black_stays (t + 1 + B) (L - B) (fun r hr => by
    have h := hw (B + r) (by omega)
    simpa [Nat.add_assoc] using h) hblack
  intro s hs hsL
  have h := htail (s - B) (by omega)
  rwa [show t + 1 + B + (s - B) = t + 1 + s by omega] at h

/-- The shield plus its black column-1 endpoint is the complete fixed stripe. -/
theorem stripe_after_black_run (a K : Nat)
    (hb : ∀ r, r < 9 * K → cell (a + r) 1 = true)
    (hend : cell (a + 9 * K) 1 = true) :
    ∀ p : Int, 1 ≤ p → p ≤ 2 * (K : Int) + 1 →
      cell (a + 9 * K) p = Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding.EarlyCases.stripe p := by
  have hshield := black_shield 1 K a hb
  intro p hlo hhi
  have hcast : (p.toNat : Int) = p := by omega
  by_cases hp : p % 2 = 0
  · let i := p.toNat / 2
    have hi1 : 1 ≤ i := by dsimp [i]; omega
    have hin : i ≤ K := by dsimp [i]; omega
    have heq : (1 : Int) + 2 * (i : Int) - 1 = p := by dsimp [i]; omega
    have hs := (hshield i hi1 hin).1
    rw [heq] at hs
    simpa [Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding.EarlyCases.stripe, hp] using hs
  · have hp1 : p % 2 = 1 := by omega
    by_cases hone : p = 1
    · subst p
      simpa [Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding.EarlyCases.stripe] using hend
    · let i := p.toNat / 2
      have hi1 : 1 ≤ i := by dsimp [i]; omega
      have hin : i ≤ K := by dsimp [i]; omega
      have heq : (1 : Int) + 2 * (i : Int) = p := by dsimp [i]; omega
      have hs := (hshield i hi1 hin).2
      rw [heq] at hs
      simpa [Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding.EarlyCases.stripe, hp1] using hs

/-- A long enough white tail both captures a black column 1 and regenerates
the same complete alternating prefix at the endpoint. -/
theorem tail_and_stripe (t B K L : Nat) (h0 : cell t 0 = true)
    (hwitness : ∃ p : Nat, 1 ≤ p ∧ p ≤ B ∧ cell t p = false)
    (hw : ∀ s, s < L → cell (t + 1 + s) 0 = false)
    (hL : B + 9 * K ≤ L) :
    (∀ s, B ≤ s → s ≤ L → cell (t + 1 + s) 1 = true) ∧
    (∀ p : Int, 1 ≤ p → p ≤ 2 * (K : Int) + 1 →
      cell (t + 1 + L) p = Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding.EarlyCases.stripe p) := by
  have htail := capture_after_black t B L h0 hwitness hw (by omega)
  refine ⟨htail, ?_⟩
  have hstripe := stripe_after_black_run (t + 1 + (L - 9 * K)) K (fun r hr => by
    have h := htail (L - 9 * K + r) (by omega) (by omega)
    simpa [Nat.add_assoc] using h) (by
    rw [show t + 1 + (L - 9 * K) + 9 * K = t + 1 + L by omega]
    exact htail L (by omega) (Nat.le_refl _))
  rwa [show t + 1 + (L - 9 * K) + 9 * K = t + 1 + L by omega] at hstripe

end Capture

open SelfShielded Capture
open Rule30ArbitraryWhitePadding

def change (f : Nat → Bool) (s : Nat) : Bool := xor (f s) (f (s+1))

def flips (f : Nat → Bool) (a n : Nat) : Nat :=
  (List.range n).countP (fun s => change f (a+s))

theorem flips_append (f : Nat → Bool) (a n m : Nat) :
    flips f a (n+m) = flips f a n + flips f (a+n) m := by
  simp [flips, List.range_add, List.countP_append, List.countP_map,
    Function.comp_def, Nat.add_assoc]

theorem flips_succ (f : Nat → Bool) (a n : Nat) :
    flips f a (n+1) = flips f a n + (change f (a+n)).toNat := by
  rw [flips_append]
  have single (t : Nat) : flips f t 1 = (change f t).toNat := by
    cases c : change f t <;> simp [flips, List.range_succ, c]
  rw [single]

theorem flips_cons (f : Nat → Bool) (a n : Nat) :
    flips f a (n+1) = (change f a).toNat + flips f (a+1) n := by
  rw [Nat.add_comm n 1, flips_append]
  have one := flips_succ f a 0
  simp [show flips f a 0=0 by simp [flips]] at one
  rw [one]

theorem flips_period {f : Nat → Bool} {T P : Nat}
    (per : ∀ t, T ≤ t → f (t+P) = f t) (a : Nat) (ha : T ≤ a) :
    flips f a P = flips f T P := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction k with
  | zero => rfl
  | succ k ih =>
    have first := flips_cons f (T+k) P
    have last := flips_succ f (T+k) P
    have same : change f (T+k+P) = change f (T+k) := by
      rw [change, change, show T+k+P+1 = T+k+1+P by omega]
      rw [per _ (by omega), per _ (by omega)]
    rw [same, ih] at last
    rw [show T+k.succ=T+k+1 by omega]
    omega

theorem flips_mono (f : Nat → Bool) (a : Nat) {n m : Nat} (h : n ≤ m) :
    flips f a n ≤ flips f a m := by
  rw [← Nat.add_sub_of_le h, flips_append]
  omega

private theorem black_step (n : Nat) :
    blackCount (n+1) = blackCount n + (if center n then 1 else 0) := by
  cases c : center n <;> simp [bc, List.range_succ, List.filter_append, c]

private theorem dual_counts (a n : Nat) :
    flips center a n + (center a).toNat + 2*blackCount a ≤
      2*blackCount (a+n) + (center (a+n)).toNat ∧
    flips center a n + (center (a+n)).toNat + 2*blackCount (a+n) ≤
      2*n + (center a).toNat + 2*blackCount a := by
  induction n with
  | zero => simp [flips, Nat.add_comm]
  | succ n ih =>
    rw [flips_succ, show a+n.succ=a+n+1 by omega, black_step, change]
    cases l : center (a+n) <;> cases r : center (a+n+1) <;>
      simp [l] at ih ⊢ <;> omega

/-- A cyclic change costs one endpoint of each color. -/
theorem flips_le_dual_counts {T P : Nat}
    (per : ∀ t, T ≤ t → center (t+P) = center t) :
    flips center T P ≤ 2*(blackCount (T+P) - blackCount T) ∧
    flips center T P ≤ 2*(P - (blackCount (T+P) - blackCount T)) := by
  have h := dual_counts (x := x) T P
  rw [per T (Nat.le_refl _)] at h
  omega

theorem last_black (r v : Nat) (hr : center r = true) (hrv : r < v) :
    ∃ a, r ≤ a ∧ a < v ∧ center a = true ∧
      ∀ u, a < u → u < v → center u = false := by
  induction v with
  | zero => omega
  | succ v ih =>
    cases c : center v with
    | true => exact ⟨v, by omega, by omega, c, fun u hu hv => by omega⟩
    | false =>
      obtain ⟨a,ha,hav,ca,clear⟩ := ih (by
        by_cases e : r = v
        · rw [e, c] at hr
          contradiction
        · omega)
      refine ⟨a,ha,by omega,ca,?_⟩
      intro u lo hi
      by_cases e : u=v
      · rwa [e]
      · exact clear u lo (by omega)

/-- A black run ending just before a white tick creates a determined
eastern response lasting four ticks for each shield pair. -/
theorem black_limit {T P v : Nat}
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (mismatch : cell v 1 ≠ cell (v-P) 1) (a L : Nat)
    (late : T + P ≤ a) (black : ∀ u, a ≤ u → u < a+L → center u = true)
    (ends : center (a+L) = false) (stop : a+L ≤ v) :
    L < 9 * ((v-(a+L))/4+1) := by
  let j := (v-(a+L))/4+1
  apply Classical.byContradiction
  intro bad
  have enough : 9*j ≤ L := Nat.le_of_not_lt bad
  let r := a+L-9*j
  have hr : r+9*j=a+L := by dsimp [r]; omega
  have stripe := wbAt_of_black_shield 0 j r
    (fun s hs => black _ (by omega) (by omega))
  have prevStripe := wbAt_of_black_shield 0 j (r-P) (fun s hs => by
    change center (r-P+s) = true
    rw [←per (r-P+s) (by omega)]
    exact black _ (by omega) (by omega))
  rw [hr] at stripe
  rw [show r-P+9*j=a+L-P by omega] at prevStripe
  have old : center (a+L-P) = false := by
    rw [←per (a+L-P) (by omega), show a+L-P+P=a+L by omega, ends]
  have driver (s : Nat) : cell (a+L+s) 0 = cell (a+L-P+s) 0 := by
    rw [show a+L+s=a+L-P+s+P by omega]
    exact per _ (by omega)
  have same := wbAt_agree_four (a+L) (a+L-P) 0 j ends old stripe prevStripe driver
    (v-(a+L)) (by dsimp [j]; omega)
  rw [show a+L+(v-(a+L))=v by omega,
      show a+L-P+(v-(a+L))=v-P by omega] at same
  exact mismatch same

theorem same_of_no_change {f : Nat → Bool} {s : Nat}
    (h : change f s = false) : f s = f (s+1) := by
  unfold change at h
  cases h0 : f s <;> cases h1 : f (s+1) <;> simp_all

theorem diff_of_change {f : Nat → Bool} {s : Nat}
    (h : change f s = true) : f s ≠ f (s+1) := by
  unfold change at h
  cases h0 : f s <;> cases h1 : f (s+1) <;> simp_all

open Rule30MarkedPeriods (visits trace)
open Rule30EpisodeDoublings (Covers slab_history horizon radius modulus)
open Rule30VacuumGapPeriodLocks (evol_add)

private theorem modulus_min (k : Nat) : 3 ≤ modulus k := by
  have h := Nat.two_pow_pos (3*k+6)
  unfold modulus
  omega

private theorem size_bound (k : Nat) : radius k + 2 ≤ (k+1) * 2 ^ (6*k+30) := by
  let M := modulus k
  have min : 6144 ≤ M := by
    have h := Nat.pow_le_pow_right (n:=2) (by decide) (show 6 ≤ 3*k+6 by omega)
    show 6144 ≤ 96 * 2 ^ (3*k+6)
    omega
  have upper : horizon k ≤ (k+1) * (11*M) :=
    Nat.mul_le_mul_left _ (show 10*M+30 ≤ 11*M by omega)
  have scale := Nat.mul_le_mul_left (2*M) upper
  have enough : 6144 * M ≤ M * M * (k+1) :=
    Nat.le_trans (Nat.mul_le_mul_right M min) (Nat.le_mul_of_pos_right _ (by omega))
  have eql : 2*M * ((k+1) * (11*M)) = 22 * (M*M*(k+1)) := by
    rw [show 22 = 2*11 by decide]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  rw [eql] at scale
  have cap : radius k + 2 ≤ 23 * (M*M*(k+1)) := by
    change 2*M*horizon k+4*M+2 ≤ _
    omega
  have sq : M*M = 9216 * 2^(6*k+12) := by
    dsimp [M, modulus]
    rw [Nat.mul_mul_mul_comm, ← Nat.pow_add, show 3*k+6+(3*k+6) = 6*k+12 by omega]
  have size : 23 * (M*M) ≤ 2^(6*k+30) := by
    rw [show 6*k+30 = 18+(6*k+12) by omega, Nat.pow_add 2 18]
    omega
  rw [← Nat.mul_assoc, Nat.mul_comm _ (k+1)] at cap
  exact Nat.le_trans cap (Nat.mul_le_mul_left _ size)

/-! ### One charge per change

A wide black slab east of a black date needs many changes shortly before that date. The walk back over one
period jumps over all of them at once, so each change is charged either for the slab or for the walk. -/

/-- A white cell at distance at most `radius j` east of column 0. -/
def Wit (x : Int → Bool) (t j : Nat) : Prop := ∃ i : Nat, 1 ≤ i ∧ i ≤ radius j ∧ evol x t i = false

private theorem no_wit {t j : Nat} (ht : horizon j ≤ t) (on : center t = true) (no : ¬ Wit x t j) :
    j < flips center (t - horizon j) (horizon j) := by
  let a := t - horizon j
  have id (s : Nat) : trace (evol x a) s = center (a+s) := by
    unfold trace; rw [evol_add]; rfl
  have marks : Covers (trace (evol x a)) (fun s => change center (a+s)) (horizon j) := by
    intro u _ lo
    rw [id, id, ← Nat.add_assoc]
    exact same_of_no_change lo
  refine slab_history (evol x a) j _ marks fun i lo hi => ?_
  rw [evol_add, show a + horizon j = t by dsimp [a]; omega]
  by_cases b : i = 0
  · subst i; exact on
  cases bit : cell t i with
  | true => rfl
  | false => exact (no ⟨i.toNat, by omega, by omega, by rwa [Int.toNat_of_nonneg lo]⟩).elim

private theorem gap_limit_at {T P B v : Nat}
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (mismatch : cell v 1 ≠ cell (v-P) 1) (a L : Nat)
    (late : T + P ≤ a) (black : center a = true)
    (w1 : ∃ j : Nat, 1 ≤ j ∧ j ≤ B ∧ cell a j = false)
    (w2 : ∃ j : Nat, 1 ≤ j ∧ j ≤ B ∧ cell (a-P) j = false)
    (white : ∀ u, a < u → u < a+1+L → center u = false)
    (stop : a+1+L ≤ v) :
    L < B + 9 * ((v-(a+1+L)+1)/2) := by
  let d := v-(a+1+L)
  let j := (d+1)/2
  apply Classical.byContradiction
  intro bad
  have enough : B + 9*j ≤ L := Nat.le_of_not_lt bad
  have prev : center (a-P) = true := by
    rw [←per (a-P) (by omega), show a-P+P = a by omega, black]
  have stripe := (tail_and_stripe a B j L black w1
    (fun s hs => white _ (by omega) (by omega)) enough).2
  have prevStripe := (tail_and_stripe (a-P) B j L prev w2
    (fun s hs => by
      change center (a-P+1+s) = false
      rw [←per (a-P+1+s) (by omega)]
      exact white _ (by omega) (by omega)) enough).2
  have driver (s : Nat) : cell (a+1+L+s) 0 = cell (a-P+1+L+s) 0 := by
    rw [show a+1+L+s = a-P+1+L+s+P by omega]
    exact per _ (by omega)
  have same := cone_agree (a+1+L) (a-P+1+L) (2*j+1) driver
    (fun i hi hj => (stripe i hi (by omega)).trans (prevStripe i hi (by omega)).symm)
    d 1 (by decide) (by dsimp [j]; omega)
  rw [show a+1+L+d=v by dsimp [d]; omega,
      show a-P+1+L+d=v-P by dsimp [d]; omega] at same
  exact mismatch same

/-- The first change of a window that contains one. -/
theorem first_change (f : Nat → Bool) (u : Nat) : ∀ m, 0 < flips f u m →
    ∃ b, u ≤ b ∧ b < u+m ∧ change f b = true ∧ flips f u m = flips f b (u+m-b) := by
  intro m
  induction m generalizing u with
  | zero => intro h; simp [flips] at h
  | succ m ih =>
    intro h
    cases c : change f u with
    | true => exact ⟨u, by omega, by omega, c, by rw [show u+(m+1)-u = m+1 by omega]⟩
    | false =>
      have e := flips_cons f u m
      rw [c] at e
      simp only [Bool.toNat_false, Nat.zero_add] at e
      obtain ⟨b, h1, h2, h3, h4⟩ := ih (u+1) (by omega)
      exact ⟨b, by omega, by omega, h3, by rw [e, h4, show u+1+m-b = u+(m+1)-b by omega]⟩

/-- The last change before `s`, if there is one after `c`. -/
theorem prev_change (f : Nat → Bool) (c : Nat) (hc : change f c = true) : ∀ s, c < s →
    ∃ b, c ≤ b ∧ b < s ∧ change f b = true ∧ ∀ u, b < u → u ≤ s → f u = f s := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro h
    cases e : change f s with
    | true => exact ⟨s, by omega, by omega, e, fun u a b => by rw [show u = s+1 by omega]⟩
    | false =>
      have same := same_of_no_change e
      by_cases k : c = s
      · subst k; rw [hc] at e; exact absurd e (by decide)
      obtain ⟨b, h1, h2, h3, h4⟩ := ih (by omega)
      refine ⟨b, h1, by omega, h3, fun u a k => ?_⟩
      by_cases l : u = s+1
      · rw [l]
      · rw [h4 u a (by omega), same]

private theorem least (p : Nat → Prop) : ∀ n, p n → ∃ j, j ≤ n ∧ p j ∧ (j = 0 ∨ ¬ p (j-1)) := by
  intro n
  induction n with
  | zero => exact fun h => ⟨0, by omega, h, Or.inl rfl⟩
  | succ n ih =>
    intro h
    by_cases k : p n
    · obtain ⟨j, a, b, c⟩ := ih k; exact ⟨j, by omega, b, c⟩
    · exact ⟨n+1, Nat.le_refl _, h, Or.inr k⟩

/-- The price of `n` changes. -/
private def rho (n : Nat) : Nat := (n+1) * 2 ^ (6*n+30)

private theorem rho_mono {m n : Nat} (h : m ≤ n) : rho m ≤ rho n :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

private theorem rho_step (n : Nat) : 64 * rho n ≤ rho (n+1) := by
  unfold rho
  rw [show 6*(n+1)+30 = 6+(6*n+30) by omega, Nat.pow_add 2 6, Nat.mul_left_comm]
  exact Nat.mul_le_mul (by omega) (Nat.le_refl _)

private theorem rho_big (n : Nat) : 1000 ≤ rho n := by
  have h : rho 0 ≤ rho n := rho_mono (Nat.zero_le _)
  exact Nat.le_trans (by decide) h

private theorem radius_rho (j : Nat) : radius j ≤ rho j := by
  have := size_bound j; unfold rho; omega

private theorem horizon_rho (j : Nat) : horizon j ≤ rho j := by
  refine Nat.le_trans ?_ (radius_rho j)
  have m := modulus_min j
  have : horizon j ≤ 2 * modulus j * horizon j := Nat.le_mul_of_pos_left _ (by omega)
  unfold radius; omega

private theorem horizon_mono {i j : Nat} (h : i ≤ j) : horizon i ≤ horizon j := by
  have m : modulus i ≤ modulus j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **Few changes of color.** At most R changes in a period P give P ≤ (R+1) * 2^(6R+35). -/
theorem period_by_changes {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) {T P R : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (few : flips center T P ≤ R) : P ≤ (R+1) * 2 ^ (6*R + 35) := by
  have last : 32 * rho R = (R+1) * 2 ^ (6*R+35) := by
    unfold rho
    rw [show 6*R+35 = 5+(6*R+30) by omega, Nat.pow_add 2 5, Nat.mul_left_comm]
  rw [← last]
  by_cases long : horizon R ≤ P
  case neg => have := horizon_rho R; omega
  have chP : ∀ t, T ≤ t → change center (t+P) = change center t := fun t ht => by
    rw [change, change, show t+P+1 = t+1+P by omega, per t ht, per _ (by omega)]
  have any : ∃ r, T + 5*P ≤ r ∧ center r = true := by
    apply Classical.byContradiction
    intro none
    exact Rule30FiniteConfigs.no_column_eventually_constant hlo hzero 0 ⟨T+5*P,false,fun t ht =>
      Bool.eq_false_iff.mpr (fun ct => none ⟨t,ht,ct⟩)⟩
  obtain ⟨r,hr,cr⟩ := any
  obtain ⟨v,hv,_,wv,mismatch⟩ := Rule30FiniteMaskedJen.periodic_window hlo hzero (i := 0) hp per
    (r+1+lo.natAbs) (r+1+lo.natAbs-lo).toNat (by omega) (by omega)
  have wv : center v = false := wv
  obtain ⟨a,ha,av,ca,clear⟩ := last_black r v cr (by omega)
  have next : center (a+1) = false := by
    by_cases eq : a+1 = v
    · rw [eq]; exact wv
    · exact clear _ (by omega) (by omega)
  have hit : change center a = true := by rw [change, ca, next]; rfl
  obtain ⟨c, hcdef⟩ : ∃ c, c + P = a := ⟨a-P, by omega⟩
  have hc : change center c = true := by rw [← chP c (by omega), hcdef]; exact hit
  have quietTail : flips center (a+1) (v-(a+1)) = 0 := by
    refine Nat.eq_zero_of_not_pos fun h => ?_
    obtain ⟨b, h1, h2, h3, _⟩ := first_change _ _ _ h
    refine diff_of_change h3 ?_
    rw [clear b (by omega) (by omega)]
    by_cases e : b+1 = v
    · rw [e, wv]
    · rw [clear _ (by omega) (by omega)]
  -- changes after a date later than c
  have count : ∀ s, c < s → s ≤ v → flips center s (v-s) ≤ R := by
    intro s h1 h2
    have e1 := flips_append center c (s-c) (v-s)
    rw [show c+(s-c) = s by omega, show s-c+(v-s) = v-c by omega] at e1
    have e2 := flips_append center c P (v-a)
    rw [hcdef, show P+(v-a) = v-c by omega, flips_period per c (by omega)] at e2
    have e3 := flips_cons center a (v-(a+1))
    rw [show v-(a+1)+1 = v-a by omega, quietTail, hit] at e3
    have e4 := flips_cons center c (s-c-1)
    rw [show s-c-1+1 = s-c by omega, hc] at e4
    simp only [Bool.toNat_true] at e3 e4
    omega
  have walk : ∀ s, c < s → s ≤ v → (s = v ∨ change center s = true) → v - s ≤ 4 * rho (flips center s (v-s)) → P ≤ 32 * rho R := by
    intro s
    induction s using Nat.strongRecOn with
    | _ s ih =>
      intro cs sv kind good
      obtain ⟨b, cb, bs, chb, run⟩ := prev_change center c hc s cs
      have nR := count s cs sv
      have hflip : flips center b (v-b) = flips center b (s-b) + flips center s (v-s) := by
        have := flips_append center b (s-b) (v-s)
        rwa [show s-b+(v-s) = v-b by omega, show b+(s-b) = s by omega] at this
      have own : 1 ≤ flips center b (s-b) := by
        have := flips_cons center b (s-b-1)
        rw [show s-b-1+1 = s-b by omega, chb] at this
        simp only [Bool.toNat_true] at this; omega
      -- the next stop: j changes before b, at most `rho j` earlier
      have stop : ∃ j e, j ≤ R ∧ e ≤ b ∧ T ≤ e ∧ change center e = true ∧ j ≤ flips center e (b-e) ∧
          v - e ≤ 6 * (v-s) + 2 * rho j + 20 := by
        have ne := diff_of_change chb
        rw [run (b+1) (by omega) (by omega)] at ne
        cases bit : center s with
        | true =>
          have sv' : s < v := by
            refine Nat.lt_of_le_of_ne sv fun e => ?_
            rw [e, wv] at bit; exact absurd bit (by decide)
          have ends : center (s+1) = false := by
            rcases kind with e | e
            · omega
            · have := diff_of_change e
              rw [bit] at this
              cases k : center (s+1)
              · rfl
              · rw [k] at this; exact absurd rfl this
          have lim := black_limit per mismatch (b+1) (s-b) (by omega)
            (fun u h1 h2 => (run u (by omega) (by omega)).trans bit)
            (by rw [show b+1+(s-b) = s+1 by omega]; exact ends) (by omega)
          rw [show b+1+(s-b) = s+1 by omega] at lim
          exact ⟨0, b, by omega, Nat.le_refl _, by omega, chb, by omega, by omega⟩
        | false =>
          have cbb : center b = true := by
            rw [bit] at ne; cases k : center b <;> simp_all
          have cbP : center (b-P) = true := by
            rw [← per (b-P) (by omega), show b-P+P = b by omega]; exact cbb
          have few' : ∀ t, T + horizon R ≤ t → flips center (t-horizon R) (horizon R) ≤ R := fun t ht => by
            have h1 := flips_mono center (t-horizon R) long
            rw [flips_period per _ (by omega)] at h1
            omega
          have top : Wit x b R ∧ Wit x (b-P) R := by
            constructor
            · refine Classical.byContradiction fun no => ?_
              have := no_wit (by omega) cbb no
              have := few' b (by omega)
              omega
            · refine Classical.byContradiction fun no => ?_
              have := no_wit (by omega) cbP no
              have := few' (b-P) (by omega)
              omega
          obtain ⟨j, jR, both, small⟩ := least (fun j => Wit x b j ∧ Wit x (b-P) j) R top
          have lim := gap_limit_at per mismatch b (s-b-1) (by omega) cbb both.1 both.2
            (fun u h1 h2 => (run u h1 (by omega)).trans bit) (by omega)
          rw [show b+1+(s-b-1) = s by omega] at lim
          have rj := radius_rho j
          rcases small with j0 | no
          · exact ⟨j, b, jR, Nat.le_refl _, by omega, chb, by omega, by omega⟩
          by_cases j0 : j = 0
          · exact ⟨j, b, jR, Nat.le_refl _, by omega, chb, by omega, by omega⟩
          have hm : horizon (j-1) ≤ horizon R := horizon_mono (by omega)
          have hr := Nat.le_trans (horizon_rho (j-1)) (rho_mono (show j-1 ≤ j by omega))
          have many : j-1 < flips center (b-horizon (j-1)) (horizon (j-1)) := by
            by_cases w : Wit x b (j-1)
            · have := no_wit (t:=b-P) (by omega) cbP fun w' => no ⟨w, w'⟩
              have sh : ∀ m, flips center (b-P-horizon (j-1)) m = flips center (b-horizon (j-1)) m := by
                intro m
                unfold flips
                refine List.countP_congr fun s _ => ?_
                rw [← chP (b-P-horizon (j-1)+s) (by omega),
                  show b-P-horizon (j-1)+s+P = b-horizon (j-1)+s by omega]
              rwa [sh] at this
            · exact no_wit (by omega) cbb w
          obtain ⟨e, h1, h2, h3, h4⟩ := first_change _ _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) many)
          rw [show b-horizon (j-1)+horizon (j-1)-e = b-e by omega] at h4
          exact ⟨j, e, jR, by omega, by omega, h3, by omega, by omega⟩
      obtain ⟨j, e, jR, eb, _, che, many, dist⟩ := stop
      have big := rho_big R
      by_cases out : e ≤ c
      · have h1 := rho_mono nR
        have h2 := rho_mono jR
        omega
      · refine ih e (by omega) (by omega) (by omega) (Or.inr che) ?_
        have h3 := flips_append center e (b-e) (v-b)
        rw [show b-e+(v-b) = v-e by omega, show e+(b-e) = b by omega] at h3
        have n1 := rho_mono (show flips center s (v-s) + 1 ≤ flips center e (v-e) by omega)
        have n2 := rho_mono (show j + 1 ≤ flips center e (v-e) by omega)
        have s1 := rho_step (flips center s (v-s))
        have s2 := rho_step j
        have b1 := rho_big (flips center s (v-s))
        omega
  exact walk v (by omega) (Nat.le_refl _) (Or.inl rfl) (by omega)

/-- **Few black cells.** At most K black cells in a period give at most 2K changes. -/
theorem period_by_black {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) {T P K : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t)
    (few : blackCount (T+P) - blackCount T ≤ K) : P ≤ (2*K+1) * 2 ^ (12*K + 35) := by
  have cap := (flips_le_dual_counts per).1
  have := period_by_changes hlo hzero (R:=2*K) hp per (by omega)
  rwa [show 6*(2*K)+35 = 12*K+35 by omega] at this

/-! ### Every column -/

theorem shift (x : Int → Bool) (i : Int) : ∀ t p, evol (fun p => x (p + i)) t p = evol x t (p + i) := by
  intro t
  induction t with
  | zero => intro p; rfl
  | succ t ih =>
    intro p
    show rule (evol _ t (p - 1)) (evol _ t p) (evol _ t (p + 1)) =
      rule (evol x t (p + i - 1)) (evol x t (p + i)) (evol x t (p + i + 1))
    rw [ih, ih, ih, show p - 1 + i = p + i - 1 by omega, show p + 1 + i = p + i + 1 by omega]

theorem col_shift (x : Int → Bool) (i : Int) :
    (col fun p => x (p + i)) = fun t => evol x t i := by
  funext t; show evol _ t 0 = _; rw [shift, Int.zero_add]

/-- **Few color changes, every column.** If column i of a configuration with a leftmost black cell has period
P from time T on, and changes its color at most R times in one period, then P ≤ (R + 1) * 2^(6R + 35). -/
theorem every_column_changes {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {T P R : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → evol x (t + P) i = evol x t i)
    (few : flips (fun t => evol x t i) T P ≤ R) : P ≤ (R + 1) * 2 ^ (6 * R + 35) := by
  rw [← col_shift] at few
  refine period_by_changes (x := fun p => x (p + i)) (lo := lo - i)
    (by show x (lo - i + i) = true; rw [Int.sub_add_cancel]; exact hlo)
    (fun p h => hzero _ (by omega)) hp (fun t ht => ?_) few
  rw [col_shift]; exact per t ht

/-- **Few black cells, every column.** The same with at most K black cells in one period: P ≤ (2K + 1) * 2^(12K + 35). -/
theorem every_column_black {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {T P K : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → evol x (t + P) i = evol x t i)
    (few : ((List.range (T + P)).filter fun t => evol x t i).length -
      ((List.range T).filter fun t => evol x t i).length ≤ K) : P ≤ (2 * K + 1) * 2 ^ (12 * K + 35) := by
  have e := col_shift x i
  refine period_by_black (x := fun p => x (p + i)) (lo := lo - i) (T := T)
    (by show x (lo - i + i) = true; rw [Int.sub_add_cancel]; exact hlo)
    (fun p h => hzero _ (by omega)) hp (fun t ht => ?_) ?_
  · rw [col_shift]; exact per t ht
  · unfold bc; rw [e]; exact few

end Rule30ColumnPeriods
end Ruliology.CellularAutomata
