module

public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodThreeCoupledEntry
public import Ruliology.CellularAutomata.Rule30RunTransitions
public import Ruliology.CellularAutomata.Rule30WhiteTenWall
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-!
# Sharp coupled entry for the period-four word `0011`

Let a Rule 30 row be white strictly west of `-W`, with arbitrary east.
Write `d` for the first depth greater than `W` congruent to 2 modulo 7.
If column 0 follows `0011` through tick `N` inclusive, `4 ∣ N` and `d ≤ N`,
at least one of columns 1 and 2 is black at `N` (`coupled_enters_0011`).
Continuing the block forces column 1 to read `110` at phases 1, 2, 3.
For the single black cell with a tail starting at age `T` this gives
`Rule30PeriodFourSkeleton.skeleton_0011` with the explicit starting age
`T + firstBlock T`, where `firstBlock` rounds the depth up to a multiple of four.

A true OR persists from block to block. A miss would force column -1
to read `0101`. By west agreement from `Rule30PeriodThreeCoupledEntry`,
the initial west would then agree through depth `N` with the period-seven
ether centered at column 4. Its black at depth `d` is impossible.
Truncating that ether at the west cut misses at every earlier block start
and first changes the center at tick `d` (`sharp_0011`).

This quantifies the right-hand skeleton. The west statement `C3 w0011`
and the exclusion of an eventual `0011` or of least period four remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFourCoupled0011

open Rule30Jen Rule30Realization Rule30Ether
open Rule30PeriodThreeCoupledEntry (evol_left evol_west_eq_of_col0_colM1 evol_cell)
open Rule30WhiteTenWall (evol_step)
open Rule30PeriodFourSkeleton (K0011 wAt_0011)

def Clock (c : Int → Bool) (N : Nat) : Prop :=
  ∀ t, t ≤ N → evol c t 0 = decide (2 ≤ t % 4)

def gate (c : Int → Bool) (t : Nat) : Bool := evol c t 1 || evol c t 2

/-- The depth of the first black of the reference row beyond the west cut. -/
def depth0011 (W : Nat) : Nat := 7 * ((W + 5) / 7) + 2

theorem depth_spec (W : Nat) :
    W < depth0011 W ∧ depth0011 W % 7 = 2 ∧
    ∀ j, W < j → j % 7 = 2 → depth0011 W ≤ j := by
  unfold depth0011
  refine ⟨by omega, by omega, ?_⟩
  intro j hj hmod
  omega

def firstBlock (W : Nat) : Nat := 4 * ((depth0011 W + 3) / 4)

theorem firstBlock_spec (W : Nat) :
    depth0011 W ≤ firstBlock W ∧ firstBlock W % 4 = 0 ∧
    ∀ j, depth0011 W ≤ j → j % 4 = 0 → firstBlock W ≤ j := by
  unfold firstBlock
  refine ⟨by omega, by omega, ?_⟩
  intro j hj hmod
  omega

private theorem white_step {c : Int → Bool} {t : Nat} (h : evol c t 0 = false) :
    evol c (t+1) 1 = gate c t := by
  rw [evol_step c t 0 1 2 (by decide) (by decide), h] <;>
    unfold gate rule <;> cases evol c t 1 <;> cases evol c t 2 <;> rfl

private theorem first_two {c : Int → Bool} {t : Nat}
    (h0 : evol c t 0 = false) (h1 : evol c (t+1) 0 = false)
    (hit : gate c t = true) :
    evol c (t+1) 1 = true ∧ evol c (t+2) 1 = true := by
  have one := (white_step h0).trans hit
  refine ⟨one, ?_⟩
  show evol c (t+1+1) 1 = true
  rw [white_step h1, gate, one] <;> rfl

/-- A hit yields the three fixed phases of column 1. -/
theorem response_0011 {c : Int → Bool} {t : Nat}
    (h0 : evol c t 0 = false) (h1 : evol c (t+1) 0 = false)
    (h2 : evol c (t+2) 0 = true) (hit : gate c t = true) :
    evol c (t+1) 1 = true ∧ evol c (t+2) 1 = true ∧ evol c (t+3) 1 = false := by
  obtain ⟨one, two⟩ := first_two h0 h1 hit
  refine ⟨one, two, ?_⟩
  show evol c (t+2+1) 1 = false
  rw [evol_step c (t+2) 0 1 2 (by decide) (by decide), h2, two] <;> rfl

/-- A true OR at the start of a block survives its two whites and two blacks. -/
theorem persists_0011 {c : Int → Bool} {t : Nat}
    (h0 : evol c t 0 = false) (h1 : evol c (t+1) 0 = false)
    (h2 : evol c (t+2) 0 = true) (h3 : evol c (t+3) 0 = true)
    (hit : gate c t = true) : gate c (t+4) = true := by
  have off := (response_0011 h0 h1 h2 hit).2.2
  show (evol c (t+3+1) 1 || evol c (t+3+1) 2) = true
  rw [evol_step c (t+3) 0 1 2 (by decide) (by decide),
      evol_step c (t+3) 1 2 3 (by decide) (by decide), h3, off]
  cases evol c (t+3) 2 <;> cases evol c (t+3) 3 <;> rfl

private theorem block {c : Int → Bool} {N t : Nat}
    (clk : Clock c N) (phase : t % 4 = 0) (endIn : t+3 ≤ N) :
    evol c t 0 = false ∧ evol c (t+1) 0 = false ∧
    evol c (t+2) 0 = true ∧ evol c (t+3) 0 = true := by
  rw [clk t (by omega), clk (t+1) (by omega), clk (t+2) (by omega), clk (t+3) endIn,
      phase, show (t+1)%4 = 1 by omega, show (t+2)%4 = 2 by omega,
      show (t+3)%4 = 3 by omega]
  decide

theorem earlier_miss {c : Int → Bool} {N : Nat}
    (clk : Clock c N) (phase : N % 4 = 0) (miss : gate c N = false) :
    ∀ t, t ≤ N → t % 4 = 0 → gate c t = false := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro t ht ht0
    by_cases eq : t = N
    · subst t
      exact miss
    have prev : (N-4)%4 = 0 := by omega
    obtain ⟨h0,h1,h2,h3⟩ := block clk prev (by omega)
    have old : gate c (N-4) = false := by
      cases h : gate c (N-4) with
      | false => rfl
      | true =>
        have a := persists_0011 h0 h1 h2 h3 h
        rw [show N-4+4 = N by omega, miss] at a
        contradiction
    exact ih (N-4) (by omega) (fun j hj => clk j (by omega)) prev old t (by omega) ht0

/-- A missed block start forces the entire preceding west neighbor trace. -/
theorem backward_0011 {c : Int → Bool} {N : Nat}
    (clk : Clock c N) (phase : N % 4 = 0) (miss : gate c N = false) :
    ∀ t, t < N → evol c t (-1) = decide (t % 4 = 1 ∨ t % 4 = 3) := by
  intro t ht
  have left := evol_left c t 0
  rw [show (0 : Int)-1 = -1 by decide, show (0 : Int)+1 = 1 by decide,
      clk t (by omega), clk (t+1) (by omega)] at left
  rw [left]
  have prior := earlier_miss clk phase miss
  rcases (show t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 by omega) with p|p|p|p
  · have a := prior t (by omega) p
    have off : evol c t 1 = false := by
      unfold gate at a
      cases h : evol c t 1 <;> simp [h] at a ⊢
    rw [p, show (t+1)%4 = 1 by omega, off] <;> decide
  · have a := prior (t-1) (by omega) (by omega)
    have z : evol c (t-1) 0 = false := by
      rw [clk (t-1) (by omega), show (t-1)%4 = 0 by omega] <;> rfl
    have off := (white_step z).trans a
    rw [show t-1+1 = t by omega] at off
    rw [p, show (t+1)%4 = 2 by omega, off] <;> decide
  · rw [p, show (t+1)%4 = 3 by omega] <;> cases evol c t 1 <;> rfl
  · rw [p, show (t+1)%4 = 0 by omega] <;> cases evol c t 1 <;> rfl

/-! ### The period-seven reference and the west obstruction -/

/-- Ether column 4 at the center, with neighboring columns 3 and 5. -/
def reference (p : Int) : Bool := ether ((p+4)%7).toNat 0

theorem evol_reference : ∀ (t : Nat) (p : Int),
    evol reference t p = ether ((p+4)%7).toNat t
  | 0, _ => rfl
  | t+1, p => by
    show rule (evol reference t (p-1)) (evol reference t p) (evol reference t (p+1)) =
      ether ((p+4)%7).toNat (t+1)
    rw [evol_reference t (p-1), evol_reference t p, evol_reference t (p+1), ether_rule]
    congr 1
    · exact ether_congr (by omega) rfl
    · exact ether_congr (by omega) rfl

theorem reference_center (t : Nat) : evol reference t 0 = decide (2 ≤ t%4) := by
  rw [evol_reference]
  change ether 4 t = _
  exact (aligned_spec aligned_0011_4 t).trans (Rule30PeriodFourSkeleton.wordAt_0011 t)

theorem reference_left (t : Nat) :
    evol reference t (-1) = decide (t%4 = 1 ∨ t%4 = 3) := by
  rw [evol_reference]
  change ether 3 t = _
  unfold ether
  rcases (show t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 by omega) with p|p|p|p <;>
    rw [p] <;> decide

theorem reference_black (j : Nat) : reference (-(j : Int)) = true ↔ j % 7 = 2 := by
  have tab : ∀ i : Fin 7, ether i.val 0 = true ↔ i.val = 2 := by decide
  let k := ((-(j : Int)+4)%7).toNat
  have step : ether k 0 = true ↔ k = 2 := tab ⟨k, by dsimp [k]; omega⟩
  change ether k 0 = true ↔ _
  rw [step]
  dsimp [k]
  omega

/-- A miss determines the initial west through depth N. -/
theorem miss_forces_ether {c : Int → Bool} {N : Nat}
    (clk : Clock c N) (phase : N % 4 = 0) (miss : gate c N = false) :
    ∀ j : Nat, j ≤ N → c (-(j : Int)) = reference (-(j : Int)) := by
  have h0 : ∀ t, t ≤ N → evol c t 0 = evol reference t 0 :=
    fun t ht => (clk t ht).trans (reference_center t).symm
  have h1 : ∀ t, t < N → evol c t (-1) = evol reference t (-1) :=
    fun t ht => (backward_0011 clk phase miss t ht).trans (reference_left t).symm
  intro j hj
  exact evol_west_eq_of_col0_colM1 h0 h1 j 0 (by omega)

/-- Sharp finite entry. No support condition is imposed east of the center. -/
theorem coupled_enters_0011 {c : Int → Bool} {W N : Nat}
    (west : ∀ p : Int, p < -(W : Int) → c p = false)
    (clk : Clock c N) (phase : N % 4 = 0) (late : depth0011 W ≤ N) :
    gate c N = true := by
  cases h : gate c N with
  | true => rfl
  | false =>
    obtain ⟨lt, mod7, _⟩ := depth_spec W
    have e := miss_forces_ether clk phase h (depth0011 W) late
    rw [west (-(depth0011 W : Int)) (by omega), (reference_black (depth0011 W)).2 mod7] at e
    contradiction

theorem coupled_skeleton_0011 {c : Int → Bool} {W N : Nat}
    (west : ∀ p : Int, p < -(W : Int) → c p = false)
    (clk : Clock c (N+3)) (phase : N % 4 = 0) (late : depth0011 W ≤ N) :
    evol c (N+1) 1 = true ∧ evol c (N+2) 1 = true ∧ evol c (N+3) 1 = false := by
  obtain ⟨h0,h1,h2,_⟩ := block clk phase (by omega)
  exact response_0011 h0 h1 h2
    (coupled_enters_0011 (N := N) west (fun j hj => clk j (by omega)) phase late)

/-! ### The singleton seed -/

/-- The finite seed block, including the gate one tick beyond the last
observed black. The public run-transition lemmas apply to `cell` here. -/
theorem centre_block_0011 {T N : Nat}
    (clock : ∀ j, j ≤ N+3 → cell (T+j) 0 = decide (2 ≤ j%4))
    (phase : N % 4 = 0) (late : depth0011 T ≤ N) :
    cell (T+(N+1)) 1 = true ∧ cell (T+(N+2)) 1 = true ∧
    cell (T+(N+3)) 1 = false ∧ (cell (T+(N+4)) 1 || cell (T+(N+4)) 2) = true := by
  have clk : Clock (fun p => cell T p) (N+3) := by
    intro j hj
    rw [evol_cell]
    exact clock j hj
  have west : ∀ p : Int, p < -(T : Int) → cell T p = false := cell_eq_false_of_lt T
  have hit := coupled_enters_0011 (c := fun p => cell T p) (W := T) (N := N) west
    (fun j hj => clk j (by omega)) phase late
  obtain ⟨h0,h1,h2,h3⟩ := block clk phase (by omega)
  obtain ⟨one,two⟩ := first_two h0 h1 hit
  rw [evol_cell] at one two h2 h3
  have off := Rule30RunTransitions.pp_or (T+(N+2)) h2 (by rw [two] <;> rfl)
  exact ⟨one, two, off, Rule30RunTransitions.pp_zero (T+(N+3)) h3 off⟩

/-- `Rule30PeriodFourSkeleton.skeleton_0011` with `T' = T + firstBlock T`. -/
theorem skeleton_0011_coupled (T : Nat)
    (h : ∀ t, T ≤ t → cell t 0 = K0011.wAt ((t-T)%4)) :
    ∀ t, T + firstBlock T ≤ t →
      ((t-T)%4 = 1 → cell t 1 = true) ∧ ((t-T)%4 = 2 → cell t 1 = true) ∧
      ((t-T)%4 = 3 → cell t 1 = false) := by
  intro t ht
  let n := t-T-(t-T)%4
  obtain ⟨lo, div4, _⟩ := firstBlock_spec T
  have pn : n%4 = 0 := by unfold n; omega
  have late : depth0011 T ≤ n := by unfold n; omega
  have clock : ∀ j, j ≤ n+3 → cell (T+j) 0 = decide (2 ≤ j%4) := by
    intro j _
    rw [h (T+j) (by omega), show T+j-T = j by omega,
        wAt_0011 _ (Nat.mod_lt _ (by decide))]
  obtain ⟨one,two,off,_⟩ := centre_block_0011 clock pn late
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rwa [show t = T+(n+1) by unfold n; omega]
  · rwa [show t = T+(n+2) by unfold n; omega]
  · rwa [show t = T+(n+3) by unfold n; omega]

/-! ### Sharpness at every west width -/

def truncated (W : Nat) (p : Int) : Bool :=
  if p < -(W : Int) then false else reference p

theorem truncated_west (W : Nat) (p : Int) (hp : p < -(W : Int)) :
    truncated W p = false := by simp [truncated, hp]

private theorem near_cut (W : Nat) (p : Int) (hp : -(depth0011 W : Int) < p) :
    truncated W p = reference p := by
  by_cases h : p < -(W : Int)
  · rw [truncated_west W p h]
    cases b : reference p with
    | false => rfl
    | true =>
      have e : reference (-(((-p).toNat : Nat) : Int)) = true := by
        rwa [show -(((-p).toNat : Nat) : Int) = p by omega]
      have bad := (depth_spec W).2.2 (-p).toNat (by omega) ((reference_black _).1 e)
      omega
  · simp [truncated, h]

theorem truncated_cone (W t : Nat) (ht : t < depth0011 W) (p : Int) (hp : 0 ≤ p) :
    evol (truncated W) t p = evol reference t p := by
  apply Rule30EvasivenessCertificate.evol_cone
  intro q hq _
  exact near_cut W q (by omega)

private theorem differs_at_depth (W : Nat) :
    evol (truncated W) (depth0011 W) 0 ≠ evol reference (depth0011 W) 0 := by
  intro same
  have h0 : ∀ t, t ≤ depth0011 W → evol (truncated W) t 0 = evol reference t 0 := by
    intro t ht
    rcases Nat.eq_or_lt_of_le ht with eq|lt
    · subst t
      exact same
    · exact truncated_cone W t lt 0 (by decide)
  have h1 : ∀ t, t < depth0011 W → evol (truncated W) t (-1) = evol reference t (-1) := by
    intro t ht
    have a := evol_left (truncated W) t 0
    have b := evol_left reference t 0
    rw [show (0 : Int)-1 = -1 by decide, show (0 : Int)+1 = 1 by decide] at a b
    rw [a, b, h0 (t+1) (by omega), h0 t (by omega), truncated_cone W t ht 1 (by decide)]
  obtain ⟨lt, mod7, _⟩ := depth_spec W
  have eq : truncated W (-(depth0011 W : Int)) = reference (-(depth0011 W : Int)) :=
    evol_west_eq_of_col0_colM1 h0 h1 (depth0011 W) 0 (by omega)
  rw [truncated_west W (-(depth0011 W : Int)) (by omega),
      (reference_black (depth0011 W)).2 mod7] at eq
  contradiction

/-- One witness for every earlier aligned tick at once. The center first
differs from `0011` exactly at the missing black's depth. -/
theorem sharp_0011 (W : Nat) :
    (∀ p : Int, p < -(W : Int) → truncated W p = false) ∧
    Clock (truncated W) (depth0011 W - 1) ∧
    (∀ N, N < depth0011 W → N%4 = 0 → gate (truncated W) N = false) ∧
    evol (truncated W) (depth0011 W) 0 ≠ decide (2 ≤ depth0011 W % 4) := by
  have lt := (depth_spec W).1
  refine ⟨truncated_west W, ?_, ?_, ?_⟩
  · intro t ht
    exact (truncated_cone W t (by omega) 0 (by decide)).trans (reference_center t)
  · intro N hn ph
    rw [gate, truncated_cone W N hn 1 (by decide), truncated_cone W N hn 2 (by decide),
        evol_reference, evol_reference]
    change (ether 5 N || ether 6 N) = false
    unfold ether
    rw [ph] <;> decide
  · rw [← reference_center]
    exact differs_at_depth W

end Ruliology.CellularAutomata.Rule30PeriodFourCoupled0011
