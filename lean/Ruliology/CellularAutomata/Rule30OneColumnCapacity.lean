module

public import Std
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Exact sharp capacity of the one-column Rule 30 eastern observation channel

In the single-seed history, the left neighbor at site `x - 1` is determined by the center column
at site `x` together with the masked eastern observation `cell t (x + 1) && !cell t x`
(`actual_mask_eq`), while whenever the eastern cell is black its next value is forced to
`!cell t x` (`actual_east_if_black`).

This module determines the exact exponential growth rate of the resulting one-column masked
observation language across all finite center words `word : List Bool`:

- **Exact 3-state automaton and count law (`route_sound`, `route_complete`,
  `labels_are_distinct`, `count_eq`, `physical_mask_in_language`):** the distinct masked
  observation words of eastern columns obeying only that forcing along `word` (`EasternRun`)
  are enumerated without duplicates by
  `observations word`, whose cardinality equals the linear-matrix trace `mass (run init word)`.
- **Sharp universal upper bound (`sharp_rate_upper`, `one_column_count_upper`):** a 12-vertex
  rational invariant polytope certifies `((observations word).length : Rat) ≤ 3 * r ^ word.length`
  for every `word` and every rational `r ∈ [lowerRate, upperRate]` satisfying `3 * r ^ 4 + 1 ≤ r ^ 8`
  (`r ≈ 1.3480927... = ((3 + √13) / 2)^(1/4)`, bracketed by `algebraic_rate_bracket`).
- **Matching extremal lower bound (`extremal_count_recurrence`, `extremal_initial_counts`,
  `extremal_count_lower`):** the period-4 clock `clock n = (0001)^n` satisfies the exact
  recurrence `a (n + 2) = 3 * a (n + 1) + a n` (`a 0 = 1`, `a 1 = 4`), giving
  `r ^ (4 * n) ≤ ((observations (clock n)).length : Rat)` for every `r ∈ [lowerRate, upperRate]`
  with `r ^ 8 ≤ 3 * r ^ 4 + 1`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OneColumnCapacity

abbrev Counts := Rat × Rat × Rat

def lowerRate : Rat := 13480927/10000000
def upperRate : Rat := 13480928/10000000
def componentwise (a b : Counts) : Prop := a.1≤b.1 ∧ a.2.1≤b.2.1 ∧ a.2.2≤b.2.2
def scale (r : Rat) (v : Counts) : Counts := (r*v.1,r*v.2.1,r*v.2.2)
def mass (v : Counts) : Rat := v.1+v.2.1+v.2.2
def liftStep (c : Bool) (v : Counts) : Counts :=
  if c then (v.2.1,0,v.1+v.2.2) else (0,v.2.1+v.2.2,v.1+v.2.2)

def run (v : Counts) : List Bool → Counts
  | [] => v
  | c::cs => run (liftStep c v) cs

def init : Counts := (0,0,1)

private theorem pow_le {a b : Rat} (h : 0≤a) (le : a≤b) (k : Nat) : a^k≤b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih h)
      (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (Rat.le_trans h le)))

private theorem root_nonneg (r : Rat) (hr : 0≤r) (root : 3*r^4+1≤r^8) (k : Nat) :
    0≤r^k*(r^8-3*r^4-1) := by
  exact Rat.mul_nonneg (Rat.pow_nonneg hr) (by grind)

set_option maxHeartbeats 6000000


private theorem p0 (r : Rat) (lower : lowerRate≤r) (_upper : r≤upperRate) : 0≤r^6 := by
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have val : 0≤lowerRate^6 := by decide +kernel
  grind

private theorem p1 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤r^5-r^8+r^9 := by
  have h5 := pow_le (by decide +kernel : 0≤lowerRate) lower 5
  have h8 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 8
  have h9 := pow_le (by decide +kernel : 0≤lowerRate) lower 9
  have val : 0≤lowerRate^5-upperRate^8+lowerRate^9 := by decide +kernel
  grind

private theorem p2 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^4-r^8+r^9 := by
  have h4 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 4
  have h8 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 8
  have h9 := pow_le (by decide +kernel : 0≤lowerRate) lower 9
  have val : 0≤-upperRate^4-upperRate^8+lowerRate^9 := by decide +kernel
  grind

private theorem p3 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^4-r^8+r^10 := by
  have h4 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 4
  have h8 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 8
  have h10 := pow_le (by decide +kernel : 0≤lowerRate) lower 10
  have val : 0≤-upperRate^4-upperRate^8+lowerRate^10 := by decide +kernel
  grind

private theorem p4 (r : Rat) (lower : lowerRate≤r) (_upper : r≤upperRate) : 0≤r^7 := by
  have h7 := pow_le (by decide +kernel : 0≤lowerRate) lower 7
  have val : 0≤lowerRate^7 := by decide +kernel
  grind

private theorem p5 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^2+r^3-4*r^6+3*r^7 := by
  have h2 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 2
  have h3 := pow_le (by decide +kernel : 0≤lowerRate) lower 3
  have h6 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 6
  have h7 := pow_le (by decide +kernel : 0≤lowerRate) lower 7
  have val : 0≤-upperRate^2+lowerRate^3-4*upperRate^6+3*lowerRate^7 := by decide +kernel
  grind

private theorem p6 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^6+r^7 := by
  have h6 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 6
  have h7 := pow_le (by decide +kernel : 0≤lowerRate) lower 7
  have val : 0≤-upperRate^6+lowerRate^7 := by decide +kernel
  grind

private theorem p7 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^5+r^6 := by
  have h5 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 5
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have val : 0≤-upperRate^5+lowerRate^6 := by decide +kernel
  grind

private theorem p8 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^1-4*r^5+r^10 := by
  have h1 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 1
  have h5 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 5
  have h10 := pow_le (by decide +kernel : 0≤lowerRate) lower 10
  have val : 0≤-upperRate^1-4*upperRate^5+lowerRate^10 := by decide +kernel
  grind

private theorem p9 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-2*r^1+r^4-5*r^5+2*r^8 := by
  have h1 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 1
  have h4 := pow_le (by decide +kernel : 0≤lowerRate) lower 4
  have h5 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 5
  have h8 := pow_le (by decide +kernel : 0≤lowerRate) lower 8
  have val : 0≤-2*upperRate^1+lowerRate^4-5*upperRate^5+2*lowerRate^8 := by decide +kernel
  grind

private theorem p10 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^1-2*r^5+r^8 := by
  have h1 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 1
  have h5 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 5
  have h8 := pow_le (by decide +kernel : 0≤lowerRate) lower 8
  have val : 0≤-upperRate^1-2*upperRate^5+lowerRate^8 := by decide +kernel
  grind

private theorem p11 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^1-r^5+r^9 := by
  have h1 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 1
  have h5 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 5
  have h9 := pow_le (by decide +kernel : 0≤lowerRate) lower 9
  have val : 0≤-upperRate^1-upperRate^5+lowerRate^9 := by decide +kernel
  grind

private theorem p12 (r : Rat) (lower : lowerRate≤r) (_upper : r≤upperRate) : 0≤r^5+r^9 := by
  have h5 := pow_le (by decide +kernel : 0≤lowerRate) lower 5
  have h9 := pow_le (by decide +kernel : 0≤lowerRate) lower 9
  have val : 0≤lowerRate^5+lowerRate^9 := by decide +kernel
  grind

private theorem p13 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-1-2*r^4+r^7 := by
  have h4 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 4
  have h7 := pow_le (by decide +kernel : 0≤lowerRate) lower 7
  have val : 0≤-1-2*upperRate^4+lowerRate^7 := by decide +kernel
  grind

private theorem p14 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-2+r^3-5*r^4+2*r^7 := by
  have h3 := pow_le (by decide +kernel : 0≤lowerRate) lower 3
  have h4 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 4
  have h7 := pow_le (by decide +kernel : 0≤lowerRate) lower 7
  have val : 0≤-2+lowerRate^3-5*upperRate^4+2*lowerRate^7 := by decide +kernel
  grind

private theorem p15 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤5*r^6-r^10 := by
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have h10 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 10
  have val : 0≤5*lowerRate^6-upperRate^10 := by decide +kernel
  grind

private theorem p16 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^5+5*r^6-r^9 := by
  have h5 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 5
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have h9 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 9
  have val : 0≤-upperRate^5+5*lowerRate^6-upperRate^9 := by decide +kernel
  grind

private theorem p17 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^4+5*r^6-2*r^8 := by
  have h4 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 4
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have h8 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 8
  have val : 0≤-upperRate^4+5*lowerRate^6-2*upperRate^8 := by decide +kernel
  grind

private theorem p18 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^3+5*r^6-3*r^7 := by
  have h3 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 3
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have h7 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 7
  have val : 0≤-upperRate^3+5*lowerRate^6-3*upperRate^7 := by decide +kernel
  grind

private theorem p19 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^4+5*r^6-r^8 := by
  have h4 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 4
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have h8 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 8
  have val : 0≤-upperRate^4+5*lowerRate^6-upperRate^8 := by decide +kernel
  grind

private theorem p20 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^3+5*r^6-2*r^7 := by
  have h3 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 3
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have h7 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 7
  have val : 0≤-upperRate^3+5*lowerRate^6-2*upperRate^7 := by decide +kernel
  grind

private theorem p21 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^2+r^6 := by
  have h2 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 2
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have val : 0≤-upperRate^2+lowerRate^6 := by decide +kernel
  grind

private theorem p22 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^2+2*r^6 := by
  have h2 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 2
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have val : 0≤-upperRate^2+2*lowerRate^6 := by decide +kernel
  grind

private theorem p23 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^1-4*r^5+5*r^6 := by
  have h1 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 1
  have h5 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 5
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have val : 0≤-upperRate^1-4*upperRate^5+5*lowerRate^6 := by decide +kernel
  grind

private theorem p24 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-2*r^1-5*r^5+5*r^6 := by
  have h1 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 1
  have h5 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 5
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have val : 0≤-2*upperRate^1-5*upperRate^5+5*lowerRate^6 := by decide +kernel
  grind

private theorem p25 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-r^1-3*r^5+5*r^6 := by
  have h1 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 1
  have h5 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 5
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have val : 0≤-upperRate^1-3*upperRate^5+5*lowerRate^6 := by decide +kernel
  grind

private theorem p26 (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate) : 0≤-2-5*r^4+5*r^6 := by
  have h4 := pow_le (Rat.le_trans (by decide +kernel : 0≤lowerRate) lower) upper 4
  have h6 := pow_le (by decide +kernel : 0≤lowerRate) lower 6
  have val : 0≤-2-5*upperRate^4+5*lowerRate^6 := by decide +kernel
  grind

private def vertex (r : Rat) : Nat → Counts
  | 0 => (-r^6+r^10,0,r^6)
  | 1 => (0,r^5,r^9)
  | 2 => (0,r^4+r^8,r^8)
  | 3 => (0,r^3+2*r^7,r^7)
  | 4 => (r^4,0,r^8)
  | 5 => (r^3+r^7,0,r^7)
  | 6 => (0,r^2+3*r^6,r^6)
  | 7 => (0,r^6,r^2+2*r^6)
  | 8 => (r^1+3*r^5,0,r^5)
  | 9 => (0,r^1+3*r^5,r^1+2*r^5)
  | 10 => (r^5,0,r^1+2*r^5)
  | _ => (1+3*r^4,0,1+2*r^4)

private def dest : Nat → Bool → Nat
  | 0, b => if b then 1 else 1
  | 1, b => if b then 4 else 2
  | 2, b => if b then 5 else 3
  | 3, b => if b then 0 else 6
  | 4, b => if b then 1 else 2
  | 5, b => if b then 7 else 7
  | 6, b => if b then 8 else 6
  | 7, b => if b then 10 else 9
  | 8, b => if b then 1 else 1
  | 9, b => if b then 11 else 3
  | 10, b => if b then 2 else 2
  | _, b => if b then 7 else 7

private theorem vertex_step (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate)
    (root : 3*r^4+1≤r^8) (i : Nat) (small : i<12) (c : Bool) :
    dest i c<12 ∧ componentwise (liftStep c (vertex r i)) (scale r (vertex r (dest i c))) := by
  have hr : 0≤r := Rat.le_trans (by decide +kernel : 0≤lowerRate) lower
  have fit : dest i c<12 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases c <;> decide
  refine ⟨fit,?_⟩
  unfold componentwise
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases c
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p0 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · have h := root_nonneg r hr root 3
      simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p1 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p2 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p0 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p3 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p4 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p5 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p6 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p7 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p8 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p0 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p8 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p9 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p10 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
    · simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p11 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · have h := root_nonneg r hr root 1
      simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p12 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · have h := root_nonneg r hr root 1
      simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p13 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p14 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
  · refine ⟨?_,?_,?_⟩
    · simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p4 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind
    · have h := p14 r lower upper
      simp [vertex,dest,liftStep,scale] <;> grind

private theorem vertex_mass (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate)
    (i : Nat) (small : i<12) : mass (vertex r i)≤5*r^6 := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := p15 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p16 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p17 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p18 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p19 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p20 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p21 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p22 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p23 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p24 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p25 r lower upper
    simp [vertex,mass] <;> grind
  · have h := p26 r lower upper
    simp [vertex,mass] <;> grind


private theorem comp_trans {u v w : Counts} (a : componentwise u v) (b : componentwise v w) :
    componentwise u w :=
  ⟨Rat.le_trans a.1 b.1,Rat.le_trans a.2.1 b.2.1,Rat.le_trans a.2.2 b.2.2⟩

private theorem comp_scale {u v : Counts} (a : componentwise u v) {r : Rat} (hr : 0≤r) :
    componentwise (scale r u) (scale r v) :=
  ⟨Rat.mul_le_mul_of_nonneg_left a.1 hr,
   Rat.mul_le_mul_of_nonneg_left a.2.1 hr,Rat.mul_le_mul_of_nonneg_left a.2.2 hr⟩

private theorem comp_step {u v : Counts} (a : componentwise u v) (c : Bool) :
    componentwise (liftStep c u) (liftStep c v) := by
  obtain ⟨a,b,d⟩ := a
  cases c <;> simp [componentwise,liftStep] <;> grind

private theorem comp_mass {u v : Counts} (a : componentwise u v) : mass u≤mass v := by
  obtain ⟨a,b,c⟩ := a
  unfold mass
  grind

private theorem step_scale (c : Bool) (r : Rat) (v : Counts) :
    liftStep c (scale r v)=scale r (liftStep c v) := by
  rcases v with ⟨a,b,d⟩
  cases c <;> simp [liftStep,scale] <;> grind

private theorem scale_mul (r a : Rat) (v : Counts) :
    scale r (scale a v)=scale (r*a) v := by rcases v with ⟨x,y,z⟩; simp [scale]; grind

private theorem mass_scale (a : Rat) (v : Counts) :
    mass (scale a v)=a*mass v := by rcases v with ⟨x,y,z⟩; simp [scale,mass]; grind

private theorem run_scale (v : Counts) (a : Rat) (word : List Bool) :
    run (scale a v) word=scale a (run v word) := by
  induction word generalizing v with
  | nil => rfl
  | cons b bs ih => rw [run,step_scale,ih,run]

private theorem path_bound (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate)
    (root : 3*r^4+1≤r^8) (hr : 0≤r) (word : List Bool) (v : Counts) (i : Nat)
    (small : i<12) (a : Rat) (ha : 0≤a) (dom : componentwise v (scale a (vertex r i))) :
    ∃ j,j<12 ∧ componentwise (run v word) (scale (a*r^word.length) (vertex r j)) := by
  induction word generalizing v i a with
  | nil => exact ⟨i,small,by simpa [run] using dom⟩
  | cons c tail ih =>
    obtain ⟨fits,edge⟩ := vertex_step r lower upper root i small c
    have move := comp_step dom c
    rw [step_scale] at move
    have next := comp_trans move (comp_scale edge ha)
    rw [scale_mul] at next
    obtain ⟨j,hj,done⟩ := ih (liftStep c v) (dest i c) fits (a*r) (Rat.mul_nonneg ha hr) next
    refine ⟨j,hj,?_⟩
    rw [run,List.length_cons,Rat.pow_succ]
    have assoc : a*(r^tail.length*r)=a*r*r^tail.length := by grind
    rwa [assoc]

theorem sharp_rate_upper (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate)
    (root : 3*r^4+1≤r^8) (word : List Bool) : mass (run init word)≤3*r^word.length := by
  have pos : 0<r := by
    have p : 0<lowerRate := by decide +kernel
    grind
  have pos6 : 0<r^6 := Rat.pow_pos pos
  have base : componentwise (scale (r^6) init) (scale (3/5) (vertex r 2)) := by
    have h8 := pow_le (by decide +kernel : 0≤lowerRate) lower 8
    have h6 := pow_le (Rat.le_of_lt pos) upper 6
    have bound : upperRate^6≤(3/5)*lowerRate^8 := by decide +kernel
    have h4 := Rat.pow_nonneg (n:=4) (Rat.le_of_lt pos)
    have p8 := Rat.pow_nonneg (n:=8) (Rat.le_of_lt pos)
    simp [componentwise,init,vertex,scale] <;> grind
  obtain ⟨j,hj,endAt⟩ := path_bound r lower upper root (Rat.le_of_lt pos) word
    (scale (r^6) init) 2 (by decide) (3/5) (by decide +kernel) base
  have bound := comp_mass endAt
  rw [run_scale,mass_scale,mass_scale] at bound
  have scalePos := Rat.mul_nonneg (by decide +kernel : (0:Rat)≤3/5) (Rat.pow_nonneg (n:=word.length) (Rat.le_of_lt pos))
  have limit := Rat.mul_le_mul_of_nonneg_left (vertex_mass r lower upper j hj) scalePos
  have whole := Rat.le_trans bound limit
  have comm : (3/5*r^word.length)*(5*r^6)=r^6*(3*r^word.length) := by grind
  rw [comm] at whole
  exact Rat.le_of_mul_le_mul_left whole pos6

open Ruliology.CellularAutomata Rule30Jen

inductive Tag
  | white | black | both
  deriving DecidableEq, Repr

def allowed : Tag→Bool→Prop
  | .white,b => b=false
  | .black,b => b=true
  | .both,_ => True

def route : Tag→Bool→Bool→Option Tag
  | .white,_,false => some .both
  | .black,false,true => some .black
  | .black,true,false => some .white
  | .both,_,false => some .both
  | .both,false,true => some .black
  | _,_,_ => none

theorem route_sound (s : Tag) (c before after : Bool) (live : allowed s before)
    (physical : before=true → after= !c) :
    ∃ s',route s c (before && !c)=some s' ∧ allowed s' after := by
  cases s <;> cases c <;> cases before <;> cases after <;>
    simp [allowed,route] at live physical ⊢

theorem route_complete (s s' : Tag) (c out after : Bool)
    (choice : route s c out=some s') (target : allowed s' after) :
    ∃ before,allowed s before ∧ (before && !c)=out ∧ (before=true → after= !c) := by
  cases s <;> cases s' <;> cases c <;> cases out <;> cases after <;>
    simp [route,allowed] at choice target ⊢

abbrev Entry := Tag × List Bool

def extend (c : Bool) (s : Entry) : List Entry :=
  [false,true].filterMap fun b=>(route s.1 c b).map fun next=>(next,b::s.2)

def collect (state : List Entry) : List Bool→List Entry
  | [] => state
  | c::cs => collect (state.flatMap (extend c)) cs

def observations (word : List Bool) : List Entry := collect [(.both,[])] word

private theorem extension_label {c : Bool} {e out : Entry} (h : out ∈ extend c e) :
    ∃ b : Bool,out.2=b::e.2 := by
  obtain ⟨b,_,hit⟩ := List.mem_filterMap.mp h
  cases hs : route e.1 c b with
  | none => simp [hs] at hit
  | some tag =>
    simp only [hs,Option.map_some,Option.some.injEq] at hit
    exact ⟨b,congrArg Prod.snd hit.symm⟩

private theorem one_extension_distinct (c : Bool) (e : Entry) :
    (extend c e).Pairwise (fun a b=>a.2≠b.2) := by
  cases r0 : route e.1 c false <;> cases r1 : route e.1 c true <;>
    simp [extend,r0,r1,List.pairwise_cons]

theorem labels_are_distinct (word : List Bool) :
    (observations word).Pairwise (fun a b=>a.2≠b.2) := by
  have preserves : ∀ w (xs : List Entry),xs.Pairwise (fun a b=>a.2≠b.2) →
      (collect xs w).Pairwise (fun a b=>a.2≠b.2) := by
    intro w
    induction w with
    | nil => intro xs h; exact h
    | cons c w ih =>
      intro xs h
      change (collect (xs.flatMap (extend c)) w).Pairwise (fun a b=>a.2≠b.2)
      apply ih
      rw [List.pairwise_flatMap]
      refine ⟨fun e _=>one_extension_distinct c e,?_⟩
      refine List.Pairwise.imp (fun {a b} distinct x hx y hy same=>?_ ) h
      obtain ⟨l,hl⟩ := extension_label hx
      obtain ⟨r,hr⟩ := extension_label hy
      rw [hl,hr] at same
      exact distinct (List.cons.inj same).2
  exact preserves _ _ (by simp)

private def add (a b : Counts) : Counts := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

private def unit : Tag→Counts
  | .white => (1,0,0)
  | .black => (0,1,0)
  | .both => (0,0,1)

private def tally : List Entry→Counts
  | [] => (0,0,0)
  | a::as => add (unit a.1) (tally as)

private theorem tally_append (l r : List Entry) : tally (l++r)=add (tally l) (tally r) := by
  induction l with
  | nil =>
    rcases h : tally r with ⟨a,b,c⟩
    simp [tally,add,h] <;> grind
  | cons a l ih =>
    simp only [List.cons_append,tally,ih]
    rcases e0 : unit a.1 with ⟨b,c,d⟩
    rcases e1 : tally l with ⟨e,f,g⟩
    rcases e2 : tally r with ⟨h,i,j⟩
    simp [add] <;> grind

private theorem tally_step (c : Bool) (xs : List Entry) :
    tally (xs.flatMap (extend c))=liftStep c (tally xs) := by
  induction xs with
  | nil => cases c <;> decide +kernel
  | cons e es ih =>
    rcases e with ⟨tag,data⟩
    rw [List.flatMap_cons,tally_append,ih,tally]
    rcases h : tally es with ⟨a,b,d⟩
    cases tag <;> cases c <;> simp [extend,route,liftStep,add,tally,unit] <;> grind

private theorem collect_tally (word : List Bool) (xs : List Entry) :
    tally (collect xs word)=run (tally xs) word := by
  induction word generalizing xs with
  | nil => rfl
  | cons c cs ih => rw [collect,ih,tally_step,run]

private theorem tally_mass (xs : List Entry) : mass (tally xs)=(xs.length : Rat) := by
  induction xs with
  | nil => decide +kernel
  | cons e es ih =>
    rcases e with ⟨tag,word⟩
    have cast : ((es.length+1:Nat):Rat)=(es.length:Rat)+1 := by simp
    rw [List.length_cons,cast,←ih]
    rcases h : tally es with ⟨a,b,c⟩
    cases tag <;> simp [tally,add,mass,unit,h] <;> grind

theorem count_eq (word : List Bool) : ((observations word).length : Rat)=mass (run init word) := by
  rw [←tally_mass,observations,collect_tally]
  have eq : tally [(.both,[])] = init := by decide +kernel
  rw [eq]

def EasternRun (east : Nat→Bool) : List Bool→Nat→Prop
  | [],_ => True
  | c::cs,t => (east t=true → east (t+1)= !c) ∧ EasternRun east cs (t+1)

def record (east : Nat→Bool) : List Bool→Nat→List Bool→List Bool
  | [],_,prev => prev
  | c::cs,t,prev => record east cs (t+1) ((east t && !c)::prev)

private theorem occurs (east : Nat→Bool) (word : List Bool) (t : Nat) (previous : Entry)
    (list : List Entry) (admitEntry : previous ∈ list) (live : allowed previous.1 (east t))
    (physical : EasternRun east word t) :
    ∃ s, (s,record east word t previous.2) ∈ collect list word := by
  induction word generalizing t previous list with
  | nil => exact ⟨previous.1,admitEntry⟩
  | cons c cs ih =>
    obtain ⟨ns,routeOK,live'⟩ := route_sound previous.1 c (east t) (east (t+1)) live physical.1
    let next : Entry := (ns,(east t && !c)::previous.2)
    have found : next ∈ extend c previous := by
      unfold extend
      apply List.mem_filterMap.mpr
      refine ⟨east t && !c,?_,?_⟩
      · cases east t <;> cases c <;> decide
      · simp [routeOK,next]
    have reach : next ∈ list.flatMap (extend c) := List.mem_flatMap.mpr ⟨previous,admitEntry,found⟩
    exact ih (t+1) next _ reach live' physical.2

theorem physical_mask_in_language (east : Nat→Bool) (word : List Bool) (t : Nat)
    (physical : EasternRun east word t) :
    ∃ s, (s,record east word t []) ∈ observations word :=
  occurs east word t (.both,[]) [(.both,[])] (by simp) trivial physical

theorem one_column_count_upper (r : Rat) (lo : lowerRate≤r) (hi : r≤upperRate)
    (root : 3*r^4+1≤r^8) (word : List Bool) : ((observations word).length : Rat)≤3*r^word.length := by
  rw [count_eq]
  exact sharp_rate_upper r lo hi root word

theorem actual_mask_eq (t : Nat) (x : Int) :
    cell t (x-1)=xor (cell (t+1) x) (xor (cell t x) (cell t (x+1) && !cell t x)) := by
  have e : cell (t+1) x=rule (cell t (x-1)) (cell t x) (cell t (x+1)) := rfl
  rw [e]
  cases cell t (x-1) <;> cases cell t x <;> cases cell t (x+1) <;> decide

def clock : Nat→List Bool
  | 0 => []
  | k+1 => [false,false,false,true] ++ clock k

private def block : Counts→Counts
  | (a,b,c) => (2*a+b+3*c,0,a+c)

private theorem block_step (v : Counts) : run v [false,false,false,true]=block v := by
  rcases v with ⟨a,b,c⟩
  simp [run,liftStep,block]
  grind

private theorem run_append (a b : List Bool) (v : Counts) : run v (a++b)=run (run v a) b := by
  induction a generalizing v with
  | nil => rfl
  | cons c cs ih => exact ih (liftStep c v)

private def stages : Nat→Counts
  | 0 => init
  | k+1 => block (stages k)

private theorem clock_snoc (k : Nat) : clock (k+1)=clock k++[false,false,false,true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change [false,false,false,true]++clock (k+1)=([false,false,false,true]++clock k)++[false,false,false,true]
    rw [ih,List.append_assoc]

private theorem clock_stages (v : Nat) : run init (clock v)=stages v := by
  induction v with
  | zero => rfl
  | succ v ih => rw [clock_snoc,run_append,ih,block_step,stages]

theorem extremal_count_recurrence (n : Nat) :
    ((observations (clock (n+2))).length : Rat)=
      3*((observations (clock (n+1))).length : Rat)+(observations (clock n)).length := by
  rw [count_eq,count_eq,count_eq,clock_stages,clock_stages,clock_stages,stages,stages]
  have zero : (stages n).2.1=0 := by cases n <;> rfl
  rcases h : stages n with ⟨a,b,c⟩
  simp only [h] at zero
  subst b
  simp [block,mass]
  grind

theorem extremal_initial_counts :
    (observations (clock 0)).length=1 ∧ (observations (clock 1)).length=4 := by
  decide +kernel


theorem actual_east_if_black (t : Nat) (x : Int) (black : cell t (x+1)=true) :
    cell (t+1) (x+1)= !cell t x := by
  change rule (cell t (x+1-1)) (cell t (x+1)) (cell t (x+1+1))=_
  rw [show x+1-1=x by omega,black]
  cases cell t x <;> rfl

theorem algebraic_rate_bracket :
    lowerRate^8<3*lowerRate^4+1 ∧ 3*upperRate^4+1<upperRate^8 := by
  decide +kernel

private theorem exponent_add (r : Rat) (a b : Nat) : r^(a+b)=r^a*r^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega,Rat.pow_succ,Rat.pow_succ,ih]
    grind

theorem extremal_count_lower (r : Rat) (lower : lowerRate≤r) (upper : r≤upperRate)
    (root : r^8≤3*r^4+1) (n : Nat) :
    r^(4*n)≤((observations (clock n)).length : Rat) := by
  have hr : 0≤r := Rat.le_trans (by decide +kernel : 0≤lowerRate) lower
  have hp : r^4≤4 := by
    have e : r^4≤upperRate^4 := by
      have order : ∀ k : Nat,r^k≤upperRate^k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Rat.pow_succ,Rat.pow_succ]
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hr)
            (Rat.mul_le_mul_of_nonneg_left upper (Rat.pow_nonneg (Rat.le_trans hr upper)))
      exact order 4
    exact Rat.le_trans e (by decide +kernel)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_| k
    · have base := extremal_initial_counts.1
      rw [base]
      simp
    · have base := extremal_initial_counts.2
      rw [base]
      exact hp
    · have low := ih k (by omega)
      have mid := ih (k+1) (by omega)
      have a := Rat.mul_le_mul_of_nonneg_left root (Rat.pow_nonneg (n:=4*k) hr)
      have ringL : r^(4*(k+2))=r^(4*k)*r^8 := by
        rw [show 4*(k+2)=4*k+8 by omega,exponent_add]
      have ringR : r^(4*(k+1))=r^(4*k)*r^4 := by
        rw [show 4*(k+1)=4*k+4 by omega,exponent_add]
      rw [ringL,extremal_count_recurrence]
      rw [ringR] at mid
      grind

end Ruliology.CellularAutomata.Rule30OneColumnCapacity
