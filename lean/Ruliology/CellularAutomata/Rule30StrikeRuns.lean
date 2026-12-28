module
public import Ruliology.CellularAutomata.Rule30PeriodTwoLadder
public import Ruliology.CellularAutomata.Rule30StrikePeriods

/-!
# Rule 30: how the runs of a cluster are born and merge

Each black run of a row has a black cell under its left end and goes on in the run below that contains
this cell (`Rule30Strikes`). Several runs can go on in one run below: they merge. A run below in which
no run goes on is born there. This module counts births and mergers in each connected cluster of black
cells separately. The initial row is arbitrary up to `run_law`, and then has a leftmost black cell.

* `newborn_iff`: a run is born exactly under the middle cell of a word `11000`.
* `joined_iff`: the runs that merge into one run start exactly three cells apart, and any two
  neighbours among them form the word `01001`. So a run in which `k` runs merge has at least
  `3 * k - 2` cells.
* `run_law`: in each cluster, the change in the number of runs from row to row is births minus mergers.
* `Strip`, `exists_strip`: for each `P > 0`, the part of the picture that repeats every `P` rows, moved
  `P` cells west, up to a white diagonal. From some row `T` on, its clusters are those with period `P`
  (`Strip.follows_iff`).
* `Strip.balance`: in each cluster with period `P`, a period has as many births as mergers.
* `Strip.one_settled`: any one row `T` or later counts the clusters with period `P`, by the run starts
  west of the white diagonal whose strike is back at the start after one period.
* `Strip.no_births_iff`: such a cluster has no births below row `T` exactly when it has one run in each
  row from `T` on.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30StrikeRuns
open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30FiniteDiagonals (Ld)
open Rule30PeriodTwoLadder (sumBelow sumBelow_congr sumBelow_append le_sumBelow)
open Rule30Strikes
open Rule30StrikePeriods

/-- A black run of row `t` starts at `z`. -/
def runStart (x : Int → Bool) (t : Nat) (z : Int) : Bool := evol x t z && !evol x t (z - 1)

/-- Row `t` has the word `11000` with its middle cell at `z`. -/
def birth (x : Int → Bool) (t : Nat) (z : Int) : Bool :=
  evol x t (z - 2) && evol x t (z - 1) && !evol x t z && !evol x t (z + 1) && !evol x t (z + 2)

/-- Row `t` has the word `01001` with its first black cell at `z`. -/
def merger (x : Int → Bool) (t : Nat) (z : Int) : Bool :=
  !evol x t (z - 1) && evol x t z && !evol x t (z + 1) && !evol x t (z + 2) && evol x t (z + 3)

variable {x : Int → Bool}

private theorem under (t : Nat) (z a b c : Int) (ha : a = z - 1) (hb : b = z) (hc : c = z + 1) :
    evol x (t + 1) z = rule (evol x t a) (evol x t b) (evol x t c) := by subst ha hb hc; rfl

private theorem runStart_iff {t : Nat} {z : Int} :
    runStart x t z = true ↔ evol x t z = true ∧ evol x t (z - 1) = false := by
  simp [runStart]

/-- Row `t + 1` has a run that starts at `z` and lies under white cells only, exactly when row `t`
has the word `11000` with its middle cell at `z`. The run is then this one cell. -/
theorem newborn_iff (t : Nat) (z : Int) :
    birth x t z = true ↔ runStart x (t + 1) z = true ∧
      ∀ y, z ≤ y → (∀ v, z ≤ v → v ≤ y → evol x (t + 1) v = true) → evol x t y = false := by
  have e0 := under (x := x) t (z - 1) (z - 2) (z - 1) z (by omega) rfl (by omega)
  have e1 := under (x := x) t z (z - 1) z (z + 1) rfl rfl rfl
  have e2 := under (x := x) t (z + 1) z (z + 1) (z + 2) (by omega) rfl (by omega)
  have e3 := under (x := x) t (z + 2) (z + 1) (z + 2) (z + 3) (by omega) rfl (by omega)
  rw [runStart_iff]
  constructor
  · intro h
    have h' : evol x (t + 1) (z + 1) = false ∧
        (evol x (t + 1) z = true ∧ evol x (t + 1) (z - 1) = false) ∧ evol x t z = false := by
      rw [e0, e1, e2]; revert h; unfold birth
      cases evol x t (z - 2) <;> cases evol x t (z - 1) <;> cases evol x t z <;>
        cases evol x t (z + 1) <;> cases evol x t (z + 2) <;> simp [rule]
    refine ⟨h'.2.1, fun y hy run => ?_⟩
    by_cases e : y = z
    · rw [e]; exact h'.2.2
    · have := run (z + 1) (by omega) (by omega)
      rw [h'.1] at this; contradiction
  · rintro ⟨⟨b, w⟩, none⟩
    have h0 := none z (Int.le_refl _) (fun v h h' => by rw [show v = z by omega]; exact b)
    have h1 : evol x (t + 1) (z + 1) = true → evol x t (z + 1) = false := fun c =>
      none (z + 1) (by omega) (fun v h h' => by
        rcases (show v = z ∨ v = z + 1 by omega) with rfl | rfl <;> assumption)
    have h2 : evol x (t + 1) (z + 1) = true → evol x (t + 1) (z + 2) = true →
        evol x t (z + 2) = false := fun c d =>
      none (z + 2) (by omega) (fun v h h' => by
        rcases (show v = z ∨ v = z + 1 ∨ v = z + 2 by omega) with rfl | rfl | rfl <;> assumption)
    rw [e0] at w; rw [e1] at b; rw [e2] at h1; rw [e2, e3] at h2
    revert w b h0 h1 h2; unfold birth
    cases evol x t (z - 2) <;> cases evol x t (z - 1) <;> cases evol x t z <;>
      cases evol x t (z + 1) <;> cases evol x t (z + 2) <;> cases evol x t (z + 3) <;> simp [rule]

/-- If two runs merge, the first of them begins a word `01001`. -/
private theorem merger_of_joined {t : Nat} {i j : Int} (hi : runStart x t i = true)
    (hj : runStart x t j = true) (lt : i < j) (run : ∀ v, i ≤ v → v ≤ j → evol x (t + 1) v = true) :
    merger x t i = true ∧ i + 3 ≤ j := by
  rw [runStart_iff] at hi hj
  have e1 := under (x := x) t (i + 1) i (i + 1) (i + 2) (by omega) rfl (by omega)
  have e2 := under (x := x) t (i + 2) (i + 1) (i + 2) (i + 3) (by omega) rfl (by omega)
  rw [run (i + 1) (by omega) (by omega), hi.1] at e1
  have w : evol x t (i + 1) = false ∧ evol x t (i + 2) = false := by
    revert e1; cases evol x t (i + 1) <;> cases evol x t (i + 2) <;> simp [rule]
  have far : i + 3 ≤ j := by
    have a : j ≠ i + 1 := fun e => by rw [e, w.1] at hj; exact absurd hj.1 (by decide)
    have b : j ≠ i + 2 := fun e => by rw [e, w.2] at hj; exact absurd hj.1 (by decide)
    omega
  rw [run (i + 2) (by omega) (by omega), w.1, w.2] at e2
  refine ⟨?_, far⟩
  unfold merger
  rw [hi.1, hi.2, w.1, w.2]
  revert e2; cases evol x t (i + 3) <;> simp [rule]

private theorem merger_run {t : Nat} {i : Int} (h : merger x t i = true) :
    runStart x t i = true ∧ runStart x t (i + 3) = true ∧
      ∀ v, i ≤ v → v ≤ i + 3 → evol x (t + 1) v = true := by
  have e0 := under (x := x) t i (i - 1) i (i + 1) rfl rfl rfl
  have e1 := under (x := x) t (i + 1) i (i + 1) (i + 2) (by omega) rfl (by omega)
  have e2 := under (x := x) t (i + 2) (i + 1) (i + 2) (i + 3) (by omega) rfl (by omega)
  have e3 := under (x := x) t (i + 3) (i + 2) (i + 3) (i + 4) (by omega) rfl (by omega)
  have c : evol x t (i - 1) = false ∧ evol x t i = true ∧ evol x t (i + 1) = false ∧
      evol x t (i + 2) = false ∧ evol x t (i + 3) = true := by
    simpa [merger, and_assoc] using h
  obtain ⟨c0, c1, c2, c3, c4⟩ := c
  rw [c0, c1, c2] at e0; rw [c1, c2, c3] at e1; rw [c2, c3, c4] at e2; rw [c3, c4] at e3
  refine ⟨runStart_iff.2 ⟨c1, c0⟩,
    runStart_iff.2 ⟨c4, by rw [show i + 3 - 1 = i + 2 by omega]; exact c3⟩, fun v h h' => ?_⟩
  rcases (show v = i ∨ v = i + 1 ∨ v = i + 2 ∨ v = i + 3 by omega) with rfl | rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2
  · rw [e3]; rfl

/-- Let a run of row `t` start at `i`, and let `i < j`. A run starts at `j` and merges with the
first one into one run of row `t + 1` exactly when words `01001` lead from `i` to `j` in steps of
three cells. -/
theorem joined_iff {t : Nat} {i j : Int} (hi : runStart x t i = true) (lt : i < j) :
    (runStart x t j = true ∧ ∀ v, i ≤ v → v ≤ j → evol x (t + 1) v = true) ↔
      ∃ k : Nat, j = i + 3 * k ∧ ∀ m : Nat, m < k → merger x t (i + 3 * m) = true := by
  constructor
  · rintro ⟨hj, run⟩
    obtain ⟨n, hn⟩ : ∃ n : Nat, j - i ≤ n := ⟨(j - i).toNat, by omega⟩
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      obtain ⟨m, far⟩ := merger_of_joined hi hj lt run
      by_cases e : j = i + 3
      · refine ⟨1, by omega, fun r hr => ?_⟩
        rw [show i + 3 * (r : Int) = i by omega]; exact m
      · obtain ⟨k, hk, all⟩ := ih (i := i + 3) (merger_run m).2.1 (by omega)
          (fun v h h' => run v (by omega) h') (by omega)
        refine ⟨k + 1, by omega, fun r hr => ?_⟩
        cases r with
        | zero => simpa using m
        | succ r =>
          rw [show i + 3 * ((r + 1 : Nat) : Int) = i + 3 + 3 * r by omega]
          exact all r (by omega)
  · rintro ⟨k, rfl, all⟩
    refine ⟨?_, fun v h h' => ?_⟩
    · have a := (merger_run (all (k - 1) (by omega))).2.1
      rwa [show i + 3 * ((k - 1 : Nat) : Int) + 3 = i + 3 * k by omega] at a
    · have := (merger_run (all (min (k - 1) ((v - i) / 3).toNat) (by omega))).2.2 v
        (by omega) (by omega)
      exact this

/-! ### The law of one step -/

/-- The number of black runs of row `t` that start in the `n` cells from `a`. A run is counted as
often as `w` says at its first cell. -/
def runs (x : Int → Bool) (w : Cell → Nat) (t : Nat) (a : Int) (n : Nat) : Nat :=
  sumBelow (fun i => w (t, a + i) * (runStart x t (a + i)).toNat) n

/-- The number of runs that are born in row `t + 1` in the `n` cells from `a`, counted in the same
way. -/
def births (x : Int → Bool) (w : Cell → Nat) (t : Nat) (a : Int) (n : Nat) : Nat :=
  sumBelow (fun i => w (t + 1, a + i) * (birth x t (a + i)).toNat) n

/-- The number of mergers from row `t` to row `t + 1`, one for each word `01001`, counted in the
same way at its first black cell. -/
def mergers (x : Int → Bool) (w : Cell → Nat) (t : Nat) (a : Int) (n : Nat) : Nat :=
  sumBelow (fun i => w (t, a + i) * (merger x t (a + i)).toNat) n

/-- `w` takes a single value on each cluster. -/
def OnClusters (x : Int → Bool) (w : Cell → Nat) : Prop :=
  ∀ p q, Linked (Black x) p q → w p = w q

/-- `1` on the cluster of `p` and `0` elsewhere. -/
noncomputable def member (x : Int → Bool) (p q : Cell) : Nat :=
  open Classical in if Linked (Black x) p q then 1 else 0

/-- The indicator of a cluster can serve as the weight in `run_law` and `Strip.balance`. -/
theorem member_onClusters (p : Cell) : OnClusters x (member x p) := by
  intro a b h
  unfold member
  by_cases l : Linked (Black x) p a
  · rw [ite_eq_left l, ite_eq_left (l.trans h)]
  · rw [ite_eq_right l, ite_eq_right fun k => l (k.trans h.symm)]

/-- The run of row `t + 1` at `z - 1` has still to be joined from above by a run that starts at `z`
or further east. -/
private def pending (x : Int → Bool) (t : Nat) (z : Int) : Bool :=
  !evol x t (z - 2) && !evol x t (z - 1) && evol x t z ||
  !evol x t (z - 2) && evol x t (z - 1) && !evol x t z && !evol x t (z + 1) && evol x t (z + 2) ||
  evol x t (z - 2) && !evol x t (z - 1) && !evol x t z && evol x t (z + 1)

private theorem cell_law {w : Cell → Nat} (hw : OnClusters x w) (t : Nat) (z : Int) :
    w (t + 1, z) * (runStart x (t + 1) z).toNat + w (t, z) * (merger x t z).toNat +
        w (t + 1, z - 1) * (pending x t z).toNat =
      w (t, z) * (runStart x t z).toNat + w (t + 1, z) * (birth x t z).toNat +
        w (t + 1, z) * (pending x t (z + 1)).toNat := by
  have h1 : evol x (t + 1) (z - 1) = true → evol x (t + 1) z = true →
      w (t + 1, z - 1) = w (t + 1, z) := fun a b =>
    hw _ _ ((Linked.refl a).step (.inl ⟨rfl, .inl (by simp only; omega)⟩) b)
  have h2 : evol x t z = true → evol x (t + 1) z = true → w (t, z) = w (t + 1, z) := fun a b =>
    hw _ _ ((Linked.refl a).step (.inr ⟨rfl, .inl rfl⟩) b)
  have e0 := under (x := x) t (z - 1) (z - 2) (z - 1) z (by omega) rfl (by omega)
  have e1 := under (x := x) t z (z - 1) z (z + 1) rfl rfl rfl
  unfold runStart merger birth pending
  rw [show z + 1 - 2 = z - 1 by omega, show z + 1 - 1 = z by omega, show z + 1 + 1 = z + 2 by omega,
    show z + 1 + 2 = z + 3 by omega]
  rw [e0, e1] at h1; rw [e1] at h2; rw [e0, e1]
  generalize w (t + 1, z - 1) = u at *
  generalize w (t + 1, z) = v at *
  generalize w (t, z) = s at *
  revert h1 h2
  cases evol x t (z - 2) <;> cases evol x t (z - 1) <;> cases evol x t z <;>
    cases evol x t (z + 1) <;> cases evol x t (z + 2) <;> cases evol x t (z + 3) <;>
    simp [rule] <;> omega

/-- Births and mergers account for every change in the number of runs. The window is the `n` cells
from `a`; in row `t + 1` its last cell and the cell before its first are white. With `w = member x
p` the law counts in the cluster of `p` alone, and with `w = 1` in all clusters together. -/
theorem run_law {w : Cell → Nat} (hw : OnClusters x w) {t : Nat} {a : Int} {n : Nat}
    (west : evol x (t + 1) (a - 1) = false) (east : evol x (t + 1) (a + n - 1) = false) :
    runs x w (t + 1) a n + mergers x w t a n = runs x w t a n + births x w t a n := by
  have ends : ∀ z, evol x (t + 1) (z - 1) = false → pending x t z = false := by
    intro z h
    rw [under (x := x) t (z - 1) (z - 2) (z - 1) z (by omega) rfl (by omega)] at h
    revert h; unfold pending
    cases evol x t (z - 2) <;> cases evol x t (z - 1) <;> cases evol x t z <;> simp [rule]
  have scan : ∀ m, runs x w (t + 1) a m + mergers x w t a m +
      w (t + 1, a - 1) * (pending x t a).toNat =
      runs x w t a m + births x w t a m + w (t + 1, a + m - 1) * (pending x t (a + m)).toNat := by
    intro m
    induction m with
    | zero => simp [runs, births, mergers, sumBelow]
    | succ m ih =>
      have c := cell_law hw t (a + m)
      rw [show a + ((m + 1 : Nat) : Int) - 1 = a + m by omega,
        show a + ((m + 1 : Nat) : Int) = a + m + 1 by omega]
      simp only [runs, births, mergers, sumBelow] at ih ⊢
      omega
  have := scan n
  rw [ends _ west, ends _ east] at this
  simpa using this

/-! ### The strip of a period -/

/-- From row `T` on, the picture west of diagonal `J` repeats every `P` rows, moved `P` cells west.
Diagonal `J` is white there, and no black cell at or beyond it ends a prefix that returns at lag
`P`. -/
structure Strip (x : Int → Bool) (lo : Int) (J T P : Nat) : Prop where
  pos : 0 < P
  white : ∀ t : Nat, T ≤ t → Ld x lo J t = false
  back : ∀ q : Cell, T ≤ q.1 → diag q ≤ lo + J → PrefixReturn x q P
  cap : ∀ q : Cell, Black x q → PrefixReturn x q P → diag q < lo + J

/-- For a row with a leftmost black cell there is a strip for each `P > 0`. This is
`Rule30StrikePeriods.return_wall`. -/
theorem exists_strip {lo : Int} (left : ∀ z, z < lo → x z = false) (root : x lo = true) {P : Nat}
    (pos : 0 < P) : ∃ J T : Nat, J ≤ 2 ^ P * 2 ^ P ∧ Strip x lo J T P := by
  obtain ⟨J, T, le, white, cap, back, _⟩ := return_wall left root pos
  exact ⟨J, T, le, pos, white, back, cap⟩

private theorem strike_move {q : Cell} {P : Nat} (b : Black x q) (r : PrefixReturn x q P) : ∀ n,
    strike x (q.1 + P, q.2 - P) n = ((strike x q n).1 + P, (strike x q n).2 - P)
  | 0 => rfl
  | n + 1 => by
    rw [strike, strike_move b r n, strike]
    unfold next
    simp only
    rw [show (strike x q n).2 - P - 1 = (strike x q n).2 - 1 - P by omega,
      return_along b r n _ (by omega)]
    split
    · rfl
    · exact Prod.ext (Nat.add_right_comm _ _ _) rfl

private theorem run_west {lo : Int} (left : ∀ z, z < lo → x z = false) {t : Nat} :
    ∀ (d : Nat) (c : Int), c - (lo - t) ≤ d → evol x t c = true →
      ∃ a : Nat, runStart x t (c - a) = true ∧ (∀ v, c - a ≤ v → v ≤ c → evol x t v = true) ∧
        ∀ k : Nat, k ≤ a → strike x (t, c) k = (t, c - k) := by
  intro d
  induction d with
  | zero =>
    intro c h b
    refine ⟨0, runStart_iff.2 ⟨by simpa using b, ?_⟩, fun v h h' => ?_, fun k hk => ?_⟩
    · exact Rule30FiniteConfigs.evol_eq_false_of_lt left t _ (by omega)
    · rw [show v = c by omega]; exact b
    · obtain rfl : k = 0 := by omega
      simp [strike]
  | succ d ih =>
    intro c h b
    cases w : evol x t (c - 1) with
    | false =>
      refine ⟨0, runStart_iff.2 ⟨by simpa using b, by simpa using w⟩, fun v h h' => ?_, fun k hk => ?_⟩
      · rw [show v = c by omega]; exact b
      · obtain rfl : k = 0 := by omega
        simp [strike]
    | true =>
      obtain ⟨a, s, run, go⟩ := ih (c - 1) (by omega) w
      refine ⟨a + 1, ?_, fun v h h' => ?_, fun k hk => ?_⟩
      · rwa [show c - ((a + 1 : Nat) : Int) = c - 1 - a by omega]
      · by_cases e : v = c
        · rw [e]; exact b
        · exact run v (by omega) (by omega)
      · cases k with
        | zero => simp [strike]
        | succ k =>
          rw [show k + 1 = 1 + k by omega, strike_add,
            show strike x (t, c) 1 = (t, c - 1) by simp [strike, next, w], go k (by omega)]
          exact Prod.ext rfl (by simp only; omega)

private theorem start_down {t : Nat} {z : Int} (h : runStart x t z = true) :
    strike x (t, z) 1 = (t + 1, z) := by simp [strike, next, (runStart_iff.1 h).2]

private theorem start_black {t : Nat} {z : Int} (h : runStart x t z = true) : Black x (t, z) :=
  (runStart_iff.1 h).1

/-- Between two runs of a row whose strikes meet, some later step has a merger. -/
private theorem merger_of_meet {lo : Int} (left : ∀ z, z < lo → x z = false) :
    ∀ (m u : Nat) (y z : Int) (n : Nat), runStart x u y = true → runStart x u z = true → y < z →
      strike x (u, y) m = strike x (u, z) n →
      ∃ (t : Nat) (i : Int), u ≤ t ∧ merger x t i = true ∧ Linked (Black x) (u, y) (t, i) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u y z n hy hz lt e
    have dy := start_down hy
    have dz := start_down hz
    have by' : evol x (u + 1) y = true := by
      have := strike_black (start_black hy) 1; rwa [dy] at this
    have bz' : evol x (u + 1) z = true := by
      have := strike_black (start_black hz) 1; rwa [dz] at this
    obtain ⟨a, sa, _, ga⟩ := run_west left (y - (lo - (u + 1 : Nat))).toNat y (by omega) by'
    obtain ⟨b, sb, rb, gb⟩ := run_west left (z - (lo - (u + 1 : Nat))).toNat z (by omega) bz'
    by_cases near : z - b ≤ y
    · exact ⟨u, y, Nat.le_refl _, (merger_of_joined hy hz lt (fun v h h' => rb v (by omega) h')).1,
        .refl (start_black hy)⟩
    have ly := strike_level (x := x) (u, y) m
    have lz := strike_level (x := x) (u, z) n
    rw [e] at ly
    simp only at ly lz
    have ea : strike x (u, y) (1 + a) = (u + 1, y - a) := by rw [strike_add, dy, ga a (Nat.le_refl _)]
    have eb : strike x (u, z) (1 + b) = (u + 1, z - b) := by rw [strike_add, dz, gb b (Nat.le_refl _)]
    have eb' : strike x (u, z) (1 + b + 1) = (u + 1 + 1, z - b) := by
      rw [strike_add, eb]; exact start_down sb
    have late : 1 + a ≤ m := by
      apply Nat.le_of_not_lt; intro small
      cases m with
      | zero =>
        have r := (strike_row (x := x) (strike x (u, z) 1) (n - 1)).1
        rw [← strike_add, Nat.add_sub_of_le (by omega), ← e, dz] at r
        simp only [strike] at r; omega
      | succ k =>
        have r := (strike_row (x := x) (strike x (u, z) (1 + b + 1)) (n - (1 + b + 1))).1
        rw [← strike_add, Nat.add_sub_of_le (by omega), ← e, eb', Nat.add_comm k 1, strike_add, dy,
          ga k (by omega)] at r
        simp only at r; omega
    have rest : strike x (u + 1, y - a) (m - (1 + a)) = strike x (u + 1, z - b) (n - (1 + b)) := by
      rw [← ea, ← eb, ← strike_add, ← strike_add, Nat.add_sub_of_le late,
        Nat.add_sub_of_le (by omega), e]
    obtain ⟨t, i, ht, hm, l⟩ :=
      ih (m - (1 + a)) (by omega) (u + 1) (y - a) (z - b) _ sa sb (by omega) rest
    have l' := linked_strike (start_black hy) (1 + a)
    rw [ea] at l'
    exact ⟨t, i, by omega, hm, l'.trans l⟩

namespace Strip
variable {lo : Int} {J T P : Nat}

private theorem iterate (S : Strip x lo J T P) {q : Cell} (late : T ≤ q.1) (west : diag q ≤ lo + J) :
    ∀ k, PrefixReturn x q (k * P)
  | 0 => fun z _ => by simp
  | k + 1 => fun z hz => by
    have a := S.back (q.1 + k * P, q.2 - (k * P : Nat)) (by simp only; omega)
      (by unfold diag at west ⊢; simp only; omega) (z - (k * P : Nat)) (by simp only; omega)
    simp only at a
    rw [Nat.succ_mul, ← Nat.add_assoc,
      show z - ((k * P + P : Nat) : Int) = z - (k * P : Nat) - P by omega,
      a, S.iterate late west k z hz]

/-- From row `T` on, the black cells whose cluster has period `P` are those west of diagonal `J`. -/
theorem follows_iff (S : Strip x lo J T P) (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {q : Cell} (b : Black x q) (late : T ≤ q.1) : Follows x q P ↔ diag q < lo + J := by
  constructor
  · intro f
    obtain ⟨n, r⟩ := (follows_iff_return left root b S.pos).1 f
    have c := S.cap _ (strike_black b n) r
    have s := strike_side (W := fun t => lo + J - t) (T := T)
      (fun t ht => by rw [show lo + J - (t : Int) = lo - t + J by omega]; exact S.white t ht)
      (fun t _ => by omega) b late n
    unfold diag at c ⊢; omega
  · intro h
    exact (follows_iff_return left root b S.pos).2 ⟨0, S.back q late (Int.le_of_lt h)⟩

/-- In the strip a black cell is linked to each of its translates. -/
private theorem linked_move (S : Strip x lo J T P) (left : ∀ z, z < lo → x z = false)
    (root : x lo = true) {q : Cell} (b : Black x q) (late : T ≤ q.1) (west : diag q ≤ lo + J)
    (k : Nat) : Linked (Black x) q (q.1 + k * P, q.2 - (k * P : Nat)) := by
  have r := S.iterate late west k
  cases k with
  | zero => simpa using Linked.refl b
  | succ k =>
    obtain ⟨m, h⟩ := (follows_iff_return left root b (Nat.mul_pos (Nat.succ_pos k) S.pos)).2 ⟨0, r⟩
    have c : Black x (q.1 + (k + 1) * P, q.2 - ((k + 1) * P : Nat)) := (r _ (Int.le_refl _)).trans b
    exact (linked_iff_meet b c).2
      ⟨m + 2 * ((k + 1) * P), m, by rw [h m (Nat.le_refl _), strike_move b r]⟩

private theorem runs_period (S : Strip x lo J T P) (left : ∀ z, z < lo → x z = false)
    (root : x lo = true) {w : Cell → Nat} (hw : OnClusters x w) {t : Nat} (ht : T ≤ t) :
    runs x w (t + P) (lo - (t + P : Nat) - 1) (J + 1) = runs x w t (lo - t - 1) (J + 1) := by
  refine sumBelow_congr _ fun i hi => ?_
  have color : ∀ j : Int, j ≤ lo - t + J → evol x (t + P) (j - P) = evol x t j := fun j hj =>
    S.back (t, lo - t + J) ht (by unfold diag; simp only; omega) j hj
  have z : lo - ((t + P : Nat) : Int) - 1 + i = lo - t - 1 + i - P := by omega
  have s : runStart x (t + P) (lo - t - 1 + i - P) = runStart x t (lo - t - 1 + i) := by
    unfold runStart
    rw [color _ (by omega), show lo - t - 1 + i - P - 1 = lo - t - 1 + (i : Int) - 1 - P by omega,
      color _ (by omega)]
  rw [z, s]
  cases h : runStart x t (lo - t - 1 + i) with
  | false => simp
  | true =>
    have l := S.linked_move left root (start_black h) ht (by unfold diag; simp only; omega) 1
    rw [Nat.one_mul] at l
    rw [hw _ _ l]

private theorem step_runs (S : Strip x lo J T P) (left : ∀ z, z < lo → x z = false)
    {w : Cell → Nat} {t : Nat} (ht : T ≤ t) :
    runs x w (t + 1) (lo - t - 1) (J + 1) = runs x w (t + 1) (lo - (t + 1 : Nat) - 1) (J + 1) := by
  have first : runStart x (t + 1) (lo - (t + 1 : Nat) - 1) = false := by
    unfold runStart
    rw [Rule30FiniteConfigs.evol_eq_false_of_lt left (t + 1) _ (by omega)]; rfl
  have last : runStart x (t + 1) (lo - t - 1 + J) = false := by
    have := S.white (t + 1) (by omega)
    unfold Ld at this
    unfold runStart
    rw [show lo - t - 1 + J = lo - (t + 1 : Nat) + (J : Int) by omega, this]; rfl
  let g := fun (a : Int) (i : Nat) => w (t + 1, a + i) * (runStart x (t + 1) (a + i)).toNat
  have hl : g (lo - t - 1) J = 0 := by simp only [g, last]; rfl
  have hr : g (lo - (t + 1 : Nat) - 1) 0 = 0 := by
    simp only [g, Int.natCast_zero, Int.add_zero, first]; rfl
  show sumBelow (g (lo - t - 1)) (J + 1) = sumBelow (g (lo - (t + 1 : Nat) - 1)) (J + 1)
  rw [show sumBelow (g (lo - t - 1)) (J + 1) = sumBelow (g (lo - t - 1)) J + g (lo - t - 1) J from rfl,
    hl, Nat.add_comm J 1, sumBelow_append _ 1 J]
  simp only [sumBelow, hr, Nat.zero_add, Nat.add_zero]
  exact sumBelow_congr _ fun i _ => by
    simp only [g]
    rw [show lo - ((t + 1 : Nat) : Int) - 1 + ((1 + i : Nat) : Int) = lo - t - 1 + i by omega]

/-- In each cluster with period `P`, a period has as many births as mergers: take `w = member x p`.
-/
theorem balance (S : Strip x lo J T P) (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {w : Cell → Nat} (hw : OnClusters x w) {t : Nat} (ht : T ≤ t) :
    sumBelow (fun s => births x w (t + s) (lo - (t + s : Nat) - 1) (J + 1)) P =
      sumBelow (fun s => mergers x w (t + s) (lo - (t + s : Nat) - 1) (J + 1)) P := by
  have scan : ∀ n, runs x w (t + n) (lo - (t + n : Nat) - 1) (J + 1) +
      sumBelow (fun s => mergers x w (t + s) (lo - (t + s : Nat) - 1) (J + 1)) n =
      runs x w t (lo - t - 1) (J + 1) +
      sumBelow (fun s => births x w (t + s) (lo - (t + s : Nat) - 1) (J + 1)) n := by
    intro n
    induction n with
    | zero => simp [sumBelow]
    | succ n ih =>
      have wall := S.white (t + n + 1) (by omega)
      unfold Ld at wall
      have l := run_law hw (t := t + n) (a := lo - (t + n : Nat) - 1) (n := J + 1)
        (Rule30FiniteConfigs.evol_eq_false_of_lt left _ _ (by omega))
        (by rw [show lo - ((t + n : Nat) : Int) - 1 + ((J + 1 : Nat) : Int) - 1 =
              lo - (t + n + 1 : Nat) + J by omega]; exact wall)
      rw [S.step_runs left (by omega)] at l
      simp only [sumBelow]
      rw [← Nat.add_assoc t n 1]
      omega
  have := scan P
  rw [S.runs_period left root hw ht] at this
  omega

/-- A run of row `u` starts at `y`, and its strike is back at this start after one period: `2 * P`
steps later it is `P` rows down and `P` cells west. -/
def Settled (x : Int → Bool) (P u : Nat) (y : Int) : Prop :=
  runStart x u y = true ∧ strike x (u, y) (2 * P) = (u + P, y - P)

private theorem settled_far (S : Strip x lo J T P) {u : Nat} (hu : T ≤ u) {y : Int}
    (west : u + y ≤ lo + J) (h : Settled x P u y) : ∀ k : Nat,
      strike x (u, y) (2 * (k * P)) = (u + k * P, y - (k * P : Nat))
  | 0 => by simp [strike]
  | k + 1 => by
    have b := start_black h.1
    have m := strike_move b (S.back (u, y) hu west) (2 * (k * P))
    simp only at m
    have e : (k + 1) * P = k * P + P := Nat.succ_mul k P
    rw [show 2 * ((k + 1) * P) = 2 * P + 2 * (k * P) by omega, strike_add, h.2, m,
      S.settled_far hu west h k]
    exact Prod.ext (by simp only; omega) (by simp only; omega)

private theorem start_move (S : Strip x lo J T P) {u : Nat} (hu : T ≤ u) {y : Int}
    (west : u + y ≤ lo + J) (k : Nat) :
    runStart x (u + k * P) (y - (k * P : Nat)) = runStart x u y := by
  have r := S.iterate (q := (u, y)) hu west k
  unfold runStart
  rw [r y (Int.le_refl _), show y - ((k * P : Nat) : Int) - 1 = y - 1 - (k * P : Nat) by omega,
    r (y - 1) (by simp only; omega)]

private theorem settled_unique (S : Strip x lo J T P) {u : Nat} (hu : T ≤ u) {y z : Int}
    (wy : u + y ≤ lo + J) (wz : u + z ≤ lo + J) (hy : Settled x P u y) (hz : Settled x P u z)
    (l : Linked (Black x) (u, y) (u, z)) : ¬y < z := by
  intro lt
  obtain ⟨m, n, e⟩ := (linked_iff_meet l.head l.last).1 l
  have ly := strike_level (x := x) (u, y) m
  have lz := strike_level (x := x) (u, z) n
  rw [e] at ly
  simp only at ly lz
  have big : m ≤ 2 * (m * P) := by
    have := Nat.le_mul_of_pos_right m S.pos; omega
  have a := S.settled_far hu wy hy m
  have b := S.settled_far hu wz hz m
  have d : strike x (u + m * P, z - (m * P : Nat)) 1 = (u + m * P + 1, z - (m * P : Nat)) :=
    start_down ((S.start_move hu wz m).trans hz.1)
  have r := (strike_row (x := x) (strike x (u, z) (2 * (m * P) + 1)) ((z - y).toNat - 1)).1
  rw [← strike_add, strike_add _ (2 * (m * P)) 1, b, d] at r
  have far : strike x (u, z) (2 * (m * P) + 1 + ((z - y).toNat - 1)) =
      strike x (u, y) (2 * (m * P)) := by
    rw [show 2 * (m * P) + 1 + ((z - y).toNat - 1) = n + (2 * (m * P) - m) by omega, strike_add, ← e,
      ← strike_add, Nat.add_sub_of_le big]
  rw [far, a] at r
  simp only at r
  omega

private theorem start_in_row (left : ∀ z, z < lo → x z = false) {q : Cell} (b : Black x q) :
    ∀ d : Nat, ∃ (n : Nat) (y : Int), strike x q n = (q.1 + d, y) ∧ runStart x (q.1 + d) y = true := by
  intro d
  induction d with
  | zero =>
    obtain ⟨a, s, _, go⟩ := run_west left (q.2 - (lo - q.1)).toNat q.2 (by omega) b
    exact ⟨a, q.2 - a, go a (Nat.le_refl _), s⟩
  | succ d ih =>
    obtain ⟨n, y, e, s⟩ := ih
    have c := strike_black b (n + 1)
    have f : strike x q (n + 1) = (q.1 + (d + 1), y) := by rw [strike_add, e]; exact start_down s
    rw [f] at c
    obtain ⟨a, s', _, go⟩ := run_west left (y - (lo - (q.1 + (d + 1) : Nat))).toNat y (by omega) c
    exact ⟨n + 1 + a, y - a, by rw [strike_add, f, go a (Nat.le_refl _)], s'⟩

/-- Any one row from `T` on counts the clusters with period `P`. Each of them has exactly one
settled run start in the row, and each settled run start west of diagonal `J` belongs to one of
them. -/
theorem one_settled (S : Strip x lo J T P) (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {u : Nat} (hu : T ≤ u) :
    (∀ p, Black x p → Follows x p P → ∃ y, (Settled x P u y ∧ Linked (Black x) p (u, y)) ∧
      ∀ z, Settled x P u z → Linked (Black x) p (u, z) → z = y) ∧
    ∀ y, Settled x P u y → u + y < lo + J → Follows x (u, y) P := by
  refine ⟨fun p b f => ?_, fun y h west => (S.follows_iff left root (start_black h.1) hu).2 west⟩
  obtain ⟨m, per⟩ := f
  -- a run start of the strike of `p`, past `m`, in a row that lies whole periods below `u`
  let c := strike x p m
  have bc : Black x c := strike_black b m
  let k := c.1 + 1
  have big : c.1 ≤ u + k * P := by
    have := Nat.le_mul_of_pos_right k S.pos; omega
  obtain ⟨n, v, e, s⟩ := start_in_row left bc (u + k * P - c.1)
  rw [Nat.add_sub_of_le big] at e s
  have fc : Follows x (u + k * P, v) P := by
    have := (follows_tail (x := x) (q := p) (m + n) P).2 ⟨m, per⟩
    rwa [strike_add, e] at this
  have west : ((u + k * P : Nat) : Int) + v < lo + J :=
    (S.follows_iff left root (start_black s) (by simp only; omega)).1 fc
  have back : strike x (u + k * P, v) (2 * P) = (u + k * P + P, v - P) := by
    have := per (m + n) (by omega)
    rwa [strike_add _ (m + n), strike_add, e] at this
  let y := v + (k * P : Nat)
  have wy : (u : Int) + y ≤ lo + J := by unfold y; omega
  have hv : v = y - (k * P : Nat) := by unfold y; omega
  have sy : runStart x u y = true := by rw [← S.start_move hu wy k, ← hv]; exact s
  have ly := S.linked_move left root (start_black sy) hu wy k
  have hy : Settled x P u y := by
    refine ⟨sy, ?_⟩
    have g := strike_move (start_black sy) (S.iterate (q := (u, y)) hu wy k) (2 * P)
    simp only at g
    rw [← hv, back] at g
    have g1 := congrArg Prod.fst g
    have g2 := congrArg Prod.snd g
    simp only at g1 g2
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  have l : Linked (Black x) p (u, y) := by
    have a := linked_strike b (m + n)
    rw [strike_add, e] at a
    simp only at ly
    rw [← hv] at ly
    exact a.trans ly.symm
  refine ⟨y, ⟨hy, l⟩, fun z hz lz => ?_⟩
  have wz : (u : Int) + z ≤ lo + J := by
    have := (S.follows_iff left root lz.last hu).1 ((linked_follows lz P).1 ⟨m, per⟩)
    unfold diag at this; simp only at this; omega
  have a := S.settled_unique hu wy wz hy hz (l.symm.trans lz)
  have a' := S.settled_unique hu wz wy hz hy (lz.symm.trans l)
  omega

/-- A cluster with period `P` has no births below row `T` exactly when it has a single run in each
row from `T` on. -/
theorem no_births_iff (S : Strip x lo J T P) (left : ∀ z, z < lo → x z = false) (root : x lo = true)
    {p : Cell} (b : Black x p) (f : Follows x p P) :
    (∀ t z, T ≤ t → birth x t z = true → ¬Linked (Black x) p (t + 1, z)) ↔
      ∀ t, T ≤ t → ∃ y, (runStart x t y = true ∧ Linked (Black x) p (t, y)) ∧
        ∀ z, runStart x t z = true → Linked (Black x) p (t, z) → z = y := by
  constructor
  · intro none t ht
    obtain ⟨y, ⟨hy, ly⟩, _⟩ := (S.one_settled left root ht).1 p b f
    have apart : ∀ y z, runStart x t y = true → runStart x t z = true → Linked (Black x) p (t, y) →
        Linked (Black x) p (t, z) → ¬y < z := by
      intro y z hy hz ly lz lt
      obtain ⟨m, n, e⟩ := (linked_iff_meet ly.last lz.last).1 (ly.symm.trans lz)
      obtain ⟨r, i, hr, hm, li⟩ := merger_of_meet left m t y z n hy hz lt e
      have li' := ly.trans li
      have west := (S.follows_iff left root li.last (by simp only; omega)).1
        ((linked_follows li' P).1 f)
      unfold diag at west; simp only at west
      have east : lo - r ≤ i := by
        apply Int.le_of_not_gt; intro h
        have := li.last
        unfold Black at this; simp only at this
        rw [Rule30FiniteConfigs.evol_eq_false_of_lt left r i h] at this; contradiction
      have law := S.balance left root (member_onClusters p) (t := r) (by omega)
      have zero : sumBelow (fun s => births x (member x p) (r + s) (lo - (r + s : Nat) - 1) (J + 1)) P =
          0 := by
        have nil : ∀ g : Nat → Nat, ∀ N, (∀ s, s < N → g s = 0) → sumBelow g N = 0 := by
          intro g N h
          induction N with
          | zero => rfl
          | succ N ih => simp only [sumBelow]; rw [ih fun s hs => h s (by omega), h N (by omega)]
        refine nil _ _ fun s _ => nil _ _ fun j _ => ?_
        cases h : birth x (r + s) (lo - (r + s : Nat) - 1 + j) with
        | false => simp
        | true =>
          have out := none (r + s) _ (by omega) h
          unfold member
          rw [ite_eq_right out, Nat.zero_mul]
      have one : 1 ≤ mergers x (member x p) r (lo - r - 1) (J + 1) := by
        have := le_sumBelow
          (fun j => member x p (r, lo - r - 1 + j) * (merger x r (lo - r - 1 + j)).toNat)
          (k := (i - (lo - r - 1)).toNat) (J + 1) (by omega)
        rw [show lo - r - 1 + ((i - (lo - r - 1)).toNat : Int) = i by omega, hm] at this
        simpa [member, li', mergers] using this
      have first := le_sumBelow
        (fun s => mergers x (member x p) (r + s) (lo - (r + s : Nat) - 1) (J + 1))
        (k := 0) P S.pos
      change mergers x (member x p) r (lo - r - 1) (J + 1) ≤ _ at first
      omega
    refine ⟨y, ⟨hy.1, ly⟩, fun z hz lz => ?_⟩
    have := apart y z hy.1 hz ly lz
    have := apart z y hz hy.1 lz ly
    omega
  · intro one t z ht new l
    obtain ⟨start, clear⟩ := (newborn_iff t z).1 new
    obtain ⟨y, ⟨hy, ly⟩, _⟩ := one t ht
    obtain ⟨v, _, uniq⟩ := one (t + 1) (by omega)
    have down := linked_strike ly.last 1
    rw [start_down hy] at down
    obtain ⟨a, sa, run, go⟩ := run_west left (y - (lo - (t + 1 : Nat))).toNat y (by omega) down.last
    have la := linked_strike down.last a
    rw [go a (Nat.le_refl _)] at la
    have e := (uniq _ sa ((ly.trans down).trans la)).trans (uniq z start l).symm
    have w := clear y (by omega) (fun v h h' => run v (by omega) h')
    have by' := start_black hy
    unfold Black at by'; simp only at by'
    rw [w] at by'; contradiction

end Strip

end Ruliology.CellularAutomata.Rule30StrikeRuns
