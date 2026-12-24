module

public import Ruliology.CellularAutomata.Rule30PeriodThreeCoupledEntry

/-!
# Coupled period-three `001` trap entry at slope one

Suppose a Rule 30 configuration is white strictly west of `-W`. Its east half is arbitrary.
If the center follows `001` for `N` ticks, the first fourteen cells to its east are in
`trap001` at tick `N` whenever `N % 3 = 1` and `W + 65 ≤ N` (`coupled_enters_001`).
`coupled_enters_001_exact` gives the finer bound from the two ether alignments modulo 12.

For the single black cell, start counting at age `T`. At age `T + N` the elapsed time
required for entry drops from `3 T + 170` (`Rule30PeriodThreeEntry.centre_001`) to `T + 65`
(`centre_001_coupled`). If the center continues to follow `001`, no word in `words001`
can start at a gate tick from age `2 T + 65` on (`centre_free_001_coupled`), improving
`4 T + 172` in `Rule30PeriodThreeEntry.centre_free_001`.

`Rule30PeriodThreeCoupledEntry` obtains slope one beside `011` by reading the gate
at the only white phase. Beside `001` there are two white phases. Missing the trap
forces one fixed 14-cell code at ticks `25 + 3 i` (`Rule30PeriodThreeEntry.outside_001`).
Evolving the 14-cell ether match determines column 1 at both white phases. The overlapping
readings force the west at tick 25 to match the ether through depth `N - 35`
(`coupled_outside_001_forces_west_ether`). The first black
ether cell beyond `W + 25` lies at most five cells farther west, where the actual row is white.

For an independently driven right half, `Rule30EtherThreeSharpSlope.sharp_001` shows
that the optimal uniform slope in its east support is three. The bound here uses
coupling to the west. Exclusion of an eventual `001` center remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeCoupled001

open Rule30Jen Rule30Realization Rule30EtherThree Rule30EtherThreeErosion
open Rule30PeriodThreeEntry Rule30PeriodThreeEntryTables Rule30PeriodThreeCoupledEntry

/-- The ether column at the center for gate color `b` outside `trap001`. -/
def align001 (b : Bool) : Nat := if b then 1 else 0

/-- Distance west from depth `S` to the next black ether cell at the gate phase. -/
def offset001 (b : Bool) (S : Nat) : Nat :=
  let tab : List Nat :=
    if b then [2,1,5,4,3,2,1,1,1,1,1,3] else [1,5,4,3,2,1,1,1,1,1,3,2]
  tab.getD (S % 12) 0

/-- Depth of the first black ether cell strictly west of `-S` at the gate phase. -/
def depth001 (b : Bool) (S : Nat) : Nat := S + offset001 b S

/-- For each residue modulo 12, the first black cell beyond the cut is one to five cells away. -/
theorem offsets_small : ∀ (b : Bool) (r : Fin 12),
    1 ≤ offset001 b r.val ∧ offset001 b r.val ≤ 5 ∧
    ether3 (((-(depth001 b r.val : Int) + (align001 b : Int)) % 12).toNat) 1 = true ∧
    ∀ i : Fin 5, 0 < i.val → i.val < offset001 b r.val →
      ether3 (((-((r.val + i.val : Nat) : Int) + (align001 b : Int)) % 12).toNat) 1 = false := by
  decide +kernel

/-- At tick 25 the ether is black at the indicated depth between `S + 1` and `S + 5`. -/
theorem offset_spec (b : Bool) (S : Nat) :
    S < depth001 b S ∧ depth001 b S ≤ S + 5 ∧
    evol (etherConf (align001 b)) 25 (-(depth001 b S : Int)) = true := by
  obtain ⟨lo, hi, black, _⟩ := offsets_small b ⟨S % 12, Nat.mod_lt _ (by decide)⟩
  have hr : offset001 b (S % 12) = offset001 b S := by
    unfold offset001
    rw [Nat.mod_mod]
  change 1 ≤ offset001 b (S % 12) at lo
  change offset001 b (S % 12) ≤ 5 at hi
  change ether3 (((-(depth001 b (S % 12) : Int) + (align001 b : Int)) % 12).toNat) 1 = true at black
  unfold depth001 at black ⊢
  rw [hr] at lo hi black
  refine ⟨by omega, by omega, ?_⟩
  rw [evol_etherConf, ← black]
  exact ether3_congr (by omega) (by decide)

/-- A 14-cell ether match under the matching center fixes column 1 for fourteen ticks. -/
theorem first_column {F : Nat → Nat → Bool} (law : Rule30Ether.IsR30 F)
    {j t : Nat} (center : ∀ u, u < 14 → F (t+u) 0 = eth j 0 0 (t+u))
    (start : EtherOn F j 0 t 14) (u : Nat) (hu : u < 14) :
    F (t+u) 1 = eth j 0 1 (t+u) := by
  have slide : ∀ v, v < 14 → EtherOn F j 0 (t+v) (14-v) := by
    intro v
    induction v with
    | zero => intro _; exact start
    | succ v ih =>
      intro hv
      have prior := ih (by omega)
      rw [show 14-v = 14-(v+1)+1 by omega] at prior
      exact etherOn_step law (center v (by omega)) prior
  exact slide u hu 1 (by decide) (by omega)

/-- The repeated outside code forces the west at tick 25 to match the ether through depth `N - 35`. -/
theorem force_prefix {c : Int → Bool} {N q : Nat} (hn : N = 49 + 3*q)
    (clock : ∀ t, t < N → evol c t 0 = wordAt3 w001 t)
    (b : Bool) (codes : ∀ i, i ≤ q →
      code (rightFilm c) (25+3*i) 14 = (if b then 12831 else 9278)) :
    ∀ d, d ≤ N - 35 →
      evol c 25 (-(d : Int)) = evol (etherConf (align001 b)) 25 (-(d : Int)) := by
  let j := align001 b
  have aligned : aligned3 w001 j 0 = true := by
    unfold j align001
    cases b <;> decide
  have mid (t : Nat) (ht : t < N) : rightFilm c t 0 = eth j 0 0 t := by
    change evol c t 0 = ether3 j t
    exact (clock t ht).trans (aligned3_spec aligned t).symm
  have east (u : Nat) (hu : u < N - 35) :
      rightFilm c (25+u) 1 = eth j 0 1 (25+u) := by
    let i := min (u/3) q
    have le : i ≤ q := Nat.min_le_right _ _
    have hi : 3*i ≤ u ∧ u < 3*i+14 := by unfold i; omega
    have start : EtherOn (rightFilm c) j 0 (25+3*i) 14 := by
      refine etherOn_of_code (g := 1) (by omega) ?_ (codes i le)
      unfold j align001
      cases b <;> decide
    rw [show 25+u = 25+3*i+(u-3*i) by omega]
    exact first_column (j := j) (t := 25+3*i) (rightFilm_isR30 c)
      (fun v hv => mid (25+3*i+v) (by omega)) start (u-3*i) (by omega)
  let a := evol c 25
  let e := evol (etherConf j) 25
  have h0 (t : Nat) (ht : t ≤ N - 35) : evol a t 0 = evol e t 0 := by
    unfold a e
    rw [Rule30PeriodThreeCoupledEntry.evol_add, Rule30PeriodThreeCoupledEntry.evol_add,
        evol_etherConf]
    have m := mid (25+t) (by omega)
    unfold eth at m
    exact m.trans (ether3_congr (by omega) rfl)
  have he (t : Nat) (ht : t < N - 35) : evol a t 1 = evol e t 1 := by
    unfold a e
    rw [Rule30PeriodThreeCoupledEntry.evol_add, Rule30PeriodThreeCoupledEntry.evol_add,
        evol_etherConf]
    have m := east t ht
    unfold eth at m
    exact m.trans (ether3_congr (by omega) rfl)
  have h1 (t : Nat) (ht : t < N - 35) : evol a t (-1) = evol e t (-1) := by
    change evol a t (0-1) = evol e t (0-1)
    rw [Rule30PeriodThreeCoupledEntry.evol_left a t 0,
        Rule30PeriodThreeCoupledEntry.evol_left e t 0,
        h0 (t+1) (by omega), h0 t (by omega), show (0:Int)+1 = 1 by decide, he t ht]
  intro d hd
  exact evol_west_eq_of_col0_colM1 h0 h1 d 0 (by omega)

/-- Staying outside `trap001` at a gate tick `N ≥ 49` forces the west at tick 25 to match one of the
two ether alignments through depth `N - 35`. -/
theorem coupled_outside_001_forces_west_ether {c : Int → Bool} {N : Nat}
    (clock : ∀ j, j < N → evol c j 0 = wordAt3 w001 j)
    (hN : N % 3 = 1) (hN49 : 49 ≤ N) (no : ¬ InTrap trap001 (rightFilm c) N) :
    ∃ b : Bool, ∀ d, d ≤ N - 35 →
      evol c 25 (-(d : Int)) = evol (etherConf (align001 b)) 25 (-(d : Int)) := by
  let q := (N-49)/3
  have hn : N = 49+3*q := by unfold q; omega
  have drive : Drive (rightFilm c) false true false 1 (16+q) := by
    intro i hi
    have center (t : Nat) (ht : t < N) : rightFilm c t 0 = decide (t % 3 = 2) :=
      (clock t ht).trans (wordAt3_001 t)
    refine ⟨?_, ?_, ?_⟩
    · simpa [show (1+3*i)%3 = 1 by omega] using center (1+3*i) (by omega)
    · simpa [show (1+3*i+1)%3 = 2 by omega] using center (1+3*i+1) (by omega)
    · simpa [show (1+3*i+2)%3 = 0 by omega] using center (1+3*i+2) (by omega)
  have miss : ¬ InTrap trap001 (rightFilm c) (1+3*(16+q)) := by
    rwa [show 1+3*(16+q) = N by omega]
  rcases outside_001 (rightFilm_isR30 c) drive miss with h | h
  · exact ⟨false, force_prefix hn clock false h⟩
  · exact ⟨true, force_prefix hn clock true h⟩

/-- Coupled `001` entry when both ether alignments force a black cell beyond `W + 25`. -/
theorem coupled_enters_001_exact {c : Int → Bool} {W N : Nat}
    (hW : ∀ p : Int, p < -(W : Int) → c p = false)
    (clock : ∀ j, j < N → evol c j 0 = wordAt3 w001 j)
    (hN : N % 3 = 1)
    (late : 35 + max (depth001 false (W+25)) (depth001 true (W+25)) ≤ N) :
    InTrap trap001 (rightFilm c) N := by
  have lo := (offset_spec false (W+25)).1
  apply Classical.byContradiction
  intro no
  obtain ⟨b, match_⟩ := coupled_outside_001_forces_west_ether clock hN (by omega) no
  obtain ⟨gt, _, black⟩ := offset_spec b (W+25)
  have eq := match_ (depth001 b (W+25)) (by cases b <;> omega)
  have white := evol_west_support hW 25 (-(depth001 b (W+25) : Int)) (by omega)
  rw [white, black] at eq
  exact Bool.false_ne_true eq

/-- Coupled `001` entry at gate ticks from `W + 65` on, with arbitrary east support. -/
theorem coupled_enters_001 {c : Int → Bool} {W N : Nat}
    (hW : ∀ p : Int, p < -(W : Int) → c p = false)
    (clock : ∀ j, j < N → evol c j 0 = wordAt3 w001 j)
    (hN : N % 3 = 1) (late : W + 65 ≤ N) :
    InTrap trap001 (rightFilm c) N :=
  coupled_enters_001_exact hW clock hN (by
    have h0 := (offset_spec false (W+25)).2.1
    have h1 := (offset_spec true (W+25)).2.1
    omega)

/-! ### Single-cell trap entry and forbidden gate words -/

open Rule30Ether

/-- Single-cell `001` entry at age `T + N` under the exact residue condition on `T + 25`. -/
theorem centre_001_coupled_exact {T N : Nat}
    (clock : ∀ j, j < N → cell (T + j) 0 = wordAt3 w001 j)
    (hN : N % 3 = 1) (late : 35 + max (depth001 false (T+25)) (depth001 true (T+25)) ≤ N) :
    InTrap trap001 trueRight (T + N) := by
  let c : Int → Bool := fun p => cell T p
  have hW : ∀ p : Int, p < -(T : Int) → c p = false := fun p hp => cell_eq_false_of_lt T p hp
  have hclk : ∀ j, j < N → evol c j 0 = wordAt3 w001 j := by
    intro j hj
    rw [evol_cell]
    exact clock j hj
  have hIn := coupled_enters_001_exact hW hclk hN late
  refine trap_congr (fun p => ?_) hIn
  show cell (T + N) ((p + 1 : Nat) : Int) = evol c N ((p + 1 : Nat) : Int)
  exact (evol_cell T N ((p + 1 : Nat) : Int)).symm

/-- Single-cell `001` entry at gate ticks after at least `T + 65` ticks of the pattern. -/
theorem centre_001_coupled {T N : Nat}
    (clock : ∀ j, j < N → cell (T + j) 0 = wordAt3 w001 j)
    (hN : N % 3 = 1) (late : T + 65 ≤ N) :
    InTrap trap001 trueRight (T + N) :=
  centre_001_coupled_exact clock hN (by
    have h0 := (offset_spec false (T+25)).2.1
    have h1 := (offset_spec true (T+25)).2.1
    omega)

/-- Beside an eventual `001`, the single-cell gate avoids `words001` from any gate tick in the trap. -/
theorem centre_free_001_of_trap {T : Nat}
    (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t - T))
    {t : Nat} (le : T ≤ t) (ht : (t - T) % 3 = 1) (inTrap : InTrap trap001 trueRight t)
    {v : List Bool} (hv : v ∈ words001) :
    ¬ ∀ i, i < v.length → cell (t + 3 * i) 1 = v.getD i false := by
  intro sp
  have clock : ∀ n j, j < n → cell (T + j) 0 = wordAt3 w001 j := fun _ j _ => by
    rw [h (T + j) (by omega)]
    congr 1
    omega
  have inTrue : InTrap trap001 trueRight (T + (t - T)) := by
    rw [Nat.add_sub_of_le le]; exact inTrap
  have inHalf : InTrap trap001 (half w001 (fun p => trueRight T p) 0) (t - T) := by
    refine trap_congr (fun p => ?_) inTrue
    exact (agree trueRight_isR30 (c := fun s => wordAt3 w001 (s + 0)) (clock (t - T))
      (t - T) (Nat.le_refl _) p).symm
  refine avoids_001 (φ := 0) (by omega) inHalf hv 0 (fun i hi => ?_)
  have e := agree trueRight_isR30 (c := fun s => wordAt3 w001 (s + 0))
    (T := T) (N := t - T + 3 * i) (clock _) (t - T + 3 * i) (Nat.le_refl _) 0
  rw [← sp i hi]
  show half w001 (fun p => trueRight T p) 0 (t - T + 3 * (0 + i)) 1 = cell (t + 3 * i) 1
  rw [show t - T + 3 * (0 + i) = t - T + 3 * i by omega]
  refine e.symm.trans ?_
  show cell (T + (t - T + 3 * i)) ((0 + 1 : Nat) : Int) = cell (t + 3 * i) 1
  rw [show T + (t - T + 3 * i) = t + 3 * i by omega]
  rfl

/-- Beside an eventual `001`, the single-cell gate avoids `words001` from age `2 T + 65` on. -/
theorem centre_free_001_coupled {T : Nat}
    (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t - T))
    {t : Nat} (late : 2 * T + 65 ≤ t) (ht : (t - T) % 3 = 1)
    {v : List Bool} (hv : v ∈ words001) :
    ¬ ∀ i, i < v.length → cell (t + 3 * i) 1 = v.getD i false := by
  refine centre_free_001_of_trap h (by omega) ht ?_ hv
  have inTrue := centre_001_coupled (T := T) (N := t - T) (fun j _ => by
    rw [h (T + j) (by omega), Nat.add_sub_cancel_left]) ht (by omega)
  rw [Nat.add_sub_of_le (by omega)] at inTrue
  exact inTrue

end Ruliology.CellularAutomata.Rule30PeriodThreeCoupled001
