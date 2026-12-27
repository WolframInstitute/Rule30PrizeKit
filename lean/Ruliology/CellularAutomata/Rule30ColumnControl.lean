module

public import Ruliology.CellularAutomata.Rule30AntitheticGreenAndTauberian
public import Ruliology.CellularAutomata.Rule30BiasContraction
public import Ruliology.CellularAutomata.Rule30DensityControl
public import Ruliology.CellularAutomata.Rule30GapBirthArrival
public import Ruliology.CellularAutomata.Rule30P2Bridge
public import Ruliology.CellularAutomata.Rule30SourceEnergy
public import Ruliology.CellularAutomata.Rule30TopCoefficient

/-!
# Steering the leads of many columns at once

The lead of a column is its number of black cells so far minus its number of white cells (`lead`).
This module builds Rule 30 histories in which the leads of many columns follow prescribed targets
together. The cells of the initial row from some site eastwards are given in advance, and may be those
of a single black cell. The cells to the west are constructed.

A finite band of `w` consecutive columns, with an error that never exceeds a constant of the width:

- `control_suffix`: any schedule of targets of size at most `2^k / ((2w - 1) 4^w)`, free to change at
  every tick, if the first `k` columns have target zero. `control` is the case `k = 0`.
- `follow_alone`: the center follows any steps in `{-1, 0, 1}` divided by `4 (4r + 1) 8^r`, while the
  other `2r` columns within `r` keep bounded leads.
- `isolated`, `restless`: so the center can be biased for ever, or have no limiting density, beside
  any number of neighbors on both sides with bounded leads.

Every column of the plane, in one history:

- `stages`: a band that widens by one column on each side at prescribed times, with its own targets in
  each stage.
- `track_curves`: a different curve prescribed for the lead of each column, tracked within `o(g)` for
  any `g` that tends to infinity. The changes of a curve over long intervals must be uniformly
  sublinear in their length (`Flat`).
- `everywhere`: any choice of columns that lead, with their directions. They lead by at least `n / g n`,
  the others have leads at most `g n`, and every column has density one half.

The proof follows the band in the frame that moves one site east a tick (`shiftedCone`). There one
fresh bit west of the band flips a whole ray, and the `2w - 1` bits of a block reach every direction of
the error vector: flipping one bit flips hit `k` and no earlier hit whenever `k` OR gates are open, for
a fraction `2^-k` of the choices of the others (`pair_gate`). One choice of the block therefore lowers
the sum of the squared errors, up to a constant (`energy_step`).

A proof of `Problem2` cannot rest on the eastern half of the seed together with bounded leads in any
finite set of other columns. These histories say nothing about the center column of the single seed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ColumnControl

open Rule30Jen Rule30DensityControl Rule30SourceEnergy
open Rule30Realization (evol)
open Rule30BiasContraction (shiftedCone shiftedCone_congr)
open Rule30TopCoefficient (cons)
open Rule30AntitheticGreenAndTauberian (spinValP2)
open Rule30LeftAntiPeriod (blackCountFor blackCountFor_succ HalfDensity)
open Rule30P2Bridge (maxTo le_maxTo le_of_mul_self_le mul_self_nonneg)

/-- Black cells minus white cells in column `i` over ticks `0, …, n - 1`. -/
def lead (x : Int → Bool) (i : Int) (n : Nat) : Int :=
  2 * (blackCountFor (fun t => evol x t i) n : Int) - n

/-- One over the largest target in a band of `w` columns whose first `k` columns have target zero. -/
def inverseRadius (w k : Nat) : Int := ((2 * w - 1 : Nat) : Int) * 4 ^ (w - k) * 2 ^ k

/-- One over the largest target of the center alone among the columns within `r`. -/
def soloRadius (r : Nat) : Int := 4 * (4 * r + 1) * 8 ^ r

/-! ## Sums and spins -/

private theorem lead_eq_rsum (x : Int → Bool) (i : Int) (n : Nat) :
    lead x i n = rsum n fun t => spinValP2 (evol x t i) := by
  induction n with
  | zero => simp [lead, blackCountFor]
  | succ n ih =>
    rw [rsum_succ, ← ih, lead, lead, blackCountFor_succ]
    cases evol x n i <;> simp [spinValP2] <;> omega

private theorem lead_window (x : Int → Bool) (i : Int) (s n : Nat) :
    lead x i (s + n) - lead x i s = rsum n fun t => spinValP2 (evol x (s + t) i) := by
  rw [lead_eq_rsum, lead_eq_rsum, rsum_split]; omega

private theorem spin_bounds (b : Bool) : -1 ≤ spinValP2 b ∧ spinValP2 b ≤ 1 := by cases b <;> decide

private theorem rsum_bounds {f : Nat → Int} {c : Int} {n : Nat} (h : ∀ i, i < n → -c ≤ f i ∧ f i ≤ c) :
    -(n * c) ≤ rsum n f ∧ rsum n f ≤ n * c := by
  have a := rsum_le_rsum n fun i hi => (h i hi).1
  have b := rsum_le_rsum n fun i hi => (h i hi).2
  rw [rsum_const] at a b
  rw [Int.mul_neg] at a
  exact ⟨a, b⟩

/-- Termwise comparison of two sums over the sites from `k` to `n - 1`. -/
private theorem rsum_tail_le {f g : Nat → Int} {k n : Nat} (hk : k ≤ n) (h : ∀ i, k ≤ i → i < n →
    f i ≤ g i) :
    rsum n f - rsum k f ≤ rsum n g - rsum k g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := rsum_le_rsum d fun i hi => h (k + i) (by omega) (by omega)
  rw [rsum_split, rsum_split]; omega

/-! ## The moving ray

`shiftedCone r i 0` is the cell reached from
  site `0` of the row `r` after `i` ticks when moving one site east a
tick. The fresh bit at site `0` flips the whole ray. -/

private def hit (r : Row) (i : Nat) : Int := spinValP2 (shiftedCone r i 0)

private theorem ray_flip {r s : Row} (h0 : r 0 = !s 0) (h : ∀ j, r (j + 1) = s (j + 1)) (i : Nat) :
    shiftedCone r i 0 = !shiftedCone s i 0 := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    have e (j : Nat) (hj : 1 ≤ j) : shiftedCone r i j = shiftedCone s i j :=
      shiftedCone_congr _ _ i j fun k hk _ => by rw [show k = k - 1 + 1 by omega]; exact h _
    simp only [shiftedCone, ih, e 1 (by omega), e 2 (by omega)]; simp [rule]

private theorem hit_next_not (r : Row) (i : Nat) : hit (next r false) i = -hit (next r true) i := by
  rw [hit, hit, ray_flip (r := next r false) (s := next r true) rfl (fun _ => rfl) i]
  cases shiftedCone (next r true) i 0 <;> rfl

private theorem ray_stream {s : Nat → Row} (phys : ∀ t, OpenStep (s t) (s (t + 1))) (t i j : Nat) :
    s (t + i) (i + j) = shiftedCone (s t) i j := by
  induction i generalizing j with
  | zero => simp [shiftedCone]
  | succ i ih =>
    rw [← Nat.add_assoc, show i + 1 + j = (i + j) + 1 by omega, phys (t + i) (i + j), ih j,
      show i + j + 1 = i + (j + 1) by omega, ih, show i + j + 2 = i + (j + 2) by omega, ih]; rfl

private def dot (w : Nat) (e : Nat → Int) (r : Row) : Int := rsum w fun i => e i * hit r i

private def mass (e : Nat → Int) (k : Nat) : Int := rsum k fun i => ((e i).natAbs : Int)

/-! ## One block of `2w - 1` fresh bits -/

/-- Rows driven by the fresh bits `c 0, c 1, …`. -/
private def drive (r : Row) (c : Nat → Bool) : Nat → Row
  | 0 => r
  | t + 1 => next (drive r c t) (c t)

private def score (w : Nat) (e : Nat → Int) (r : Row) (c : Nat → Bool) (n : Nat) : Int :=
  rsum n fun t => dot w e (drive r c (t + 1))

/-- `2^k` times the average, over `k` free bits, of the best score of the bit after them. -/
private def total (w : Nat) (e : Nat → Int) : Nat → Row → Int
  | 0, r => -((dot w e (next r true)).natAbs : Int)
  | k + 1, r => total w e k (next r false) + total w e k (next r true)

private theorem dot_not (w : Nat) (e : Nat → Int) (r : Row) :
    dot w e (next r false) = -dot w e (next r true) := by
  unfold dot
  rw [← Int.neg_one_mul, ← rsum_mul]
  exact rsum_congr w fun i _ => by rw [hit_next_not]; grind

private theorem drive_cons (r : Row) (b : Bool) (c : Nat → Bool) (t : Nat) :
    drive r (cons b c) (t + 1) = drive (next r b) c t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [drive, ih]; rfl

private theorem score_cons (w : Nat) (e : Nat → Int) (r : Row) (b : Bool) (c : Nat → Bool) (n : Nat) :
    score w e r (cons b c) (n + 1) = dot w e (next r b) + score w e (next r b) c n := by
  unfold score
  rw [Nat.add_comm n, rsum_split]
  congr 1
  · simp [rsum_succ, drive, cons]
  · exact rsum_congr n fun t _ => by rw [Nat.add_comm 1, drive_cons]

/-- Some string does at least as well as the average. -/
private theorem average (w : Nat) (e : Nat →
    Int) : ∀ k r, ∃ c, 2 ^ k * score w e r c (k + 1) ≤ total w e k r := by
  intro k
  induction k with
  | zero =>
    intro r
    have d := dot_not w e r
    by_cases h : dot w e (next r true) ≤ 0
    · refine ⟨fun _ => true, ?_⟩
      simp only [score, rsum_succ, rsum_zero, drive, total]; omega
    · refine ⟨fun _ => false, ?_⟩
      simp only [score, rsum_succ, rsum_zero, drive, total]; omega
  | succ k ih =>
    intro r
    obtain ⟨c0, h0⟩ := ih (next r false)
    obtain ⟨c1, h1⟩ := ih (next r true)
    have d := dot_not w e r
    have s0 := score_cons w e r false c0 (k + 1)
    have s1 := score_cons w e r true c1 (k + 1)
    have add : 2 ^ k * score w e r (cons false c0) (k + 2) + 2 ^ k * score w e r (cons true c1)
      (k + 2) ≤
        total w e (k + 1) r := by
      rw [s0, s1, d, total]; grind
    by_cases h : 2 ^ k * score w e r (cons false c0) (k + 2) ≤
      2 ^ k * score w e r (cons true c1) (k + 2)
    · exact ⟨cons false c0, by
        change _ * score w e r _ (k + 2) ≤ _
        rw [Int.pow_succ, show (2 : Int) ^ k * 2 = 2 * 2 ^ k by omega, Int.mul_assoc]; omega⟩
    · exact ⟨cons true c1, by
        change _ * score w e r _ (k + 2) ≤ _
        rw [Int.pow_succ, show (2 : Int) ^ k * 2 = 2 * 2 ^ k by omega, Int.mul_assoc]; omega⟩

private theorem total_nonpos (w : Nat) (e : Nat → Int) : ∀ k r, total w e k r ≤ 0 := by
  intro k
  induction k with
  | zero => intro r; simp only [total]; omega
  | succ k ih => intro r; have := ih (next r false); have := ih (next r true); simp only [total]; omega

/-! ## Gates along the opposite edge of the cone

Hit `k` of a row depends on its bit `2k`. Flipping that bit flips the hit if the `k` OR gates between
  them are open.
At each layer one of the two values of one bit opens the gate and a second bit is free,
  so a fraction `2^-k` of the
rows see the flip. -/

/-- The sum of `f` over the `2^k` rows obtained from `r` by prepending `k` bits. -/
private def cube (f : Row → Int) : Nat → Row → Int
  | 0, r => f r
  | k + 1, r => cube f k (cons false r) + cube f k (cons true r)

private theorem cube_nonneg {f : Row → Int} (h : ∀ r, 0 ≤ f r) (k : Nat) (r : Row) : 0 ≤ cube f k r :=
    by
  induction k generalizing r with
  | zero => exact h _
  | succ k ih => rw [cube]; exact Int.add_nonneg (ih _) (ih _)

private theorem ray_cons (b : Bool) (r : Row) (i m : Nat) :
    shiftedCone (cons b r) i (m + 1) = shiftedCone r i m := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih =>
    simp only [shiftedCone]
    rw [ih, show m + 1 + 1 = (m + 1) + 1 by omega, ih (m + 1), show m + 1 + 2 =
      (m + 2) + 1 by omega, ih]

private theorem ray_next (r : Row) (b : Bool) (i : Nat) :
    shiftedCone (next r b) i = cons (shiftedCone (next r b) i 0) (shiftedCone r (i + 1)) := by
  have e : next r b = cons b (shiftedCone r 1) := by funext j; cases j <;> rfl
  have push (m : Nat) : shiftedCone (shiftedCone r 1) i m = shiftedCone r (i + 1) m := by
    induction i generalizing m with
    | zero => rfl
    | succ i ih => rw [shiftedCone, ih, ih, ih]; rfl
  funext j
  cases j with
  | zero => rfl
  | succ j => rw [e, ray_cons, push]; rfl

private def val (w : Nat) (e : Nat → Int) (r : Row) : Int := (dot w e r).natAbs

private theorem total_cube (w : Nat) (e : Nat → Int) (k : Nat) (r : Row) :
    cube (val w e) (k + 1) (shiftedCone r (k + 1)) = -2 * total w e k r := by
  induction k generalizing r with
  | zero =>
    have hn (b : Bool) : cons b (shiftedCone r 1) = next r b := (ray_next r b 0).symm
    simp only [cube, val, hn, dot_not, Int.natAbs_neg, total]; omega
  | succ k ih =>
    have a := ih (next r false)
    have b := ih (next r true)
    rw [ray_next, ray_flip (r := next r false) (s := next r true) rfl (fun _ => rfl)] at a
    rw [ray_next] at b
    rw [cube, total]
    cases v : shiftedCone (next r true) (k + 1) 0 <;> rw [v] at a b <;>
      simp only [Bool.not_false, Bool.not_true] at a <;> omega

/-- What the error at site `k` gains when the sites after it all work against it. -/
private def gain (w k : Nat) (e : Nat → Int) : Int := ((e k).natAbs : Int) - (mass e w - mass e (k + 1))

private theorem pair_start (w k : Nat) (hk : k < w) (e : Nat → Int) (r s : Row) (pre : ∀ i, i < 2 * k →
    r i = s i)
    (flip : shiftedCone r k 0 ≠ shiftedCone s k 0) : 2 * gain w k e ≤ val w e r + val w e s := by
  have same : rsum k (fun i => e i * hit r i) = rsum k fun i => e i * hit s i :=
    rsum_congr k fun i hi => by
      rw [hit, hit, shiftedCone_congr r s i 0 fun j _ hj => pre j (by omega)]
  have post (u : Row) : -(mass e w - mass e (k + 1)) ≤
    dot w e u - rsum (k + 1) (fun i => e i * hit u i) ∧
      dot w e u - rsum (k + 1) (fun i => e i * hit u i) ≤ mass e w - mass e (k + 1) := by
    have term (i : Nat) : -1 * ((e i).natAbs : Int) ≤ e i * hit u i ∧
      e i * hit u i ≤ ((e i).natAbs : Int) := by
      unfold hit; cases shiftedCone u i 0 <;> simp [spinValP2] <;> omega
    have a := rsum_tail_le (show k + 1 ≤ w by omega) fun i _ _ => (term i).1
    have b := rsum_tail_le (show k + 1 ≤ w by omega) fun i _ _ => (term i).2
    rw [rsum_mul, rsum_mul] at a
    unfold dot mass; omega
  have a := post r
  have b := post s
  rw [rsum_succ, same] at a
  rw [rsum_succ] at b
  unfold hit at a b
  unfold val gain
  cases c : shiftedCone r k 0 <;> cases d : shiftedCone s k 0 <;> simp [c, d,
    spinValP2] at flip a b <;> omega

private theorem pair_gate (w k : Nat) (hk : k < w) (e : Nat →
    Int) (n t : Nat) (depth : t + n = k) (r s : Row)
    (pre : ∀ i, i < 2 * t → r i = s i) (flip : shiftedCone r t 0 ≠ shiftedCone s t 0) :
    2 ^ n * (2 * gain w k e) ≤ cube (val w e) (2 * n) r + cube (val w e) (2 * n) s := by
  induction n generalizing t r s with
  | zero =>
    simp at depth; subst t; rw [Int.pow_zero, Int.one_mul]; exact pair_start w k hk e r s pre flip
  | succ n ih =>
    have opens : ∃ b, shiftedCone (cons b r) t 0 = false := by
      have h := ray_flip (r := cons false r) (s := cons true r) rfl (fun _ => rfl) t
      cases u : shiftedCone (cons true r) t 0
      · exact ⟨true, u⟩
      · exact ⟨false, h.trans (by rw [u]; rfl)⟩
    obtain ⟨b, hb⟩ := opens
    have ext (a : Bool) (i : Nat) (hi : i < 2 * (t + 1)) : cons a (cons b r) i = cons a (cons b s) i :=
      by
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 => exact pre i (by omega)
    have more (a : Bool) : shiftedCone (cons a (cons b r)) (t + 1) 0 ≠ shiftedCone (cons a (cons b s))
      (t + 1) 0 := by
      have h (j : Nat) (hj : j ≤
        1) : shiftedCone (cons a (cons b r)) t j = shiftedCone (cons a (cons b s)) t j :=
        shiftedCone_congr _ _ t j fun i _ hi => ext a i (by omega)
      have z : shiftedCone (cons a (cons b r)) t 1 = false := (ray_cons _ _ _ 0).trans hb
      change rule _ _ _ ≠ rule _ _ _
      rw [← h 0 (by omega), ← h 1 (by omega), z, ray_cons a _ t 1, ray_cons a _ t 1, ray_cons b _ t 0,
        ray_cons b _ t 0]
      cases l : shiftedCone r t 0 <;> cases u : shiftedCone s t 0 <;> simp [l, u, rule] at flip ⊢
    have z := ih (t + 1) (by omega) _ _ (ext false) (more false)
    have u := ih (t + 1) (by omega) _ _ (ext true) (more true)
    have drop (x : Row) : cube (val w e) (2 * n) (cons false (cons b x)) +
        cube (val w e) (2 * n) (cons true (cons b x)) ≤ cube (val w e) (2 * (n + 1)) x := by
      have nn (a : Bool) := cube_nonneg (f :=
        val w e) (fun _ => Int.natCast_nonneg _) (2 * n + 1) (cons a x)
      change cube (val w e) (2 * n + 1) (cons b x) ≤ cube (val w e) (2 * n + 1) (cons false x) +
        cube (val w e) (2 * n + 1) (cons true x)
      cases b <;> have := nn true <;> have := nn false <;> omega
    have := drop r
    have := drop s
    rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ n), Int.mul_assoc]; omega

private theorem cube_gate (w k : Nat) (hk : k < w) (e : Nat → Int) (n : Nat) (z : Row) :
    2 ^ (k + n) * (2 * gain w k e) ≤ cube (val w e) (2 * k + 1 + n) z := by
  induction n generalizing z with
  | zero => exact pair_gate w k hk e k 0 (by omega) (cons
    false z) (cons true z) (by omega) Bool.false_ne_true
  | succ n ih =>
    have := ih (cons false z)
    have := ih (cons true z)
    rw [← Nat.add_assoc, ← Nat.add_assoc, cube, Int.pow_succ, Int.mul_comm ((2 : Int) ^ (k + n)),
      Int.mul_assoc]
    omega

private theorem gain_le_total (w k : Nat) (hk : k < w) (e : Nat → Int) (r : Row) :
    2 ^ (2 * w - 2) * gain w k e ≤ 2 ^ k * -total w e (2 * w - 2) r := by
  have p := cube_gate w k hk e (2 * w - 2 - 2 * k) (shiftedCone r (2 * w - 2 + 1))
  rw [show 2 * k + 1 + (2 * w - 2 - 2 * k) = 2 * w - 2 + 1 by omega, total_cube] at p
  have pp := Int.mul_le_mul_of_nonneg_left p (show (0 : Int) ≤
    2 ^ k from Int.le_of_lt (Int.pow_pos (by decide)))
  rw [← Int.mul_assoc, ← Int.pow_add, show k + (k + (2 * w - 2 - 2 * k)) = 2 * w - 2 by omega] at pp
  grind

private theorem mass_le_total (w : Nat) (e : Nat → Int) (r : Row) (n k : Nat) (hk : k + n = w) :
    3 * 2 ^ (2 * w - 2) * (mass e w - mass e k) ≤ (4 ^ n - 1) * 2 ^ k * -total w e (2 * w - 2) r := by
  induction n generalizing k with
  | zero => subst hk; simp
  | succ n ih =>
    have h := ih (k + 1) (by omega)
    have g := gain_le_total w k (by omega) e r
    rw [Int.pow_succ] at h
    rw [gain] at g
    rw [show mass e (k + 1) = mass e k + ((e k).natAbs : Int) from rfl] at g h
    rw [Int.pow_succ]
    grind

/-- One choice of the block lowers the error against every suffix of the error vector at once. -/
private theorem block (w : Nat) (hw : 0 < w) (e : Nat → Int) (r : Row) :
    ∃ c, ∀ k, k ≤ w → 4 ^ w * score w e r c (2 * w - 1) ≤ -(3 * (2 ^ k * (mass e w - mass e k))) := by
  obtain ⟨c, h⟩ := average w e (2 * w - 2) r
  rw [show 2 * w - 2 + 1 = 2 * w - 1 by omega] at h
  refine ⟨c, fun k hk => ?_⟩
  have m := mass_le_total w e r (w - k) k (by omega)
  have H := total_nonpos w e (2 * w - 2) r
  have u := Int.mul_le_mul_of_nonneg_left m (show (0 : Int) ≤
    2 ^ k from Int.le_of_lt (Int.pow_pos (by decide)))
  have sq : (2 : Int) ^ k * 2 ^ k = 4 ^ k := by rw [← Int.mul_pow]; rfl
  have v : (2 : Int) ^ k * 2 ^ k * 4 ^ (w - k) = 4 ^ w := by
    rw [sq, ← Int.pow_add, show k + (w - k) = w by omega]
  have z := congrArg (fun a : Int => a * total w e (2 * w - 2) r) v
  have j := Int.mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤
    4 ^ k from Int.le_of_lt (Int.pow_pos (by decide))) H
  rw [← sq] at j
  have d := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤
    4 ^ w from Int.le_of_lt (Int.pow_pos (by decide)))
  refine Int.le_of_mul_le_mul_left (a := (2 : Int) ^ (2 * w - 2)) ?_ (Int.pow_pos (by decide))
  grind

/-! ## The energy of the error vector -/

private def energy (w : Nat) (e : Nat → Int) : Int := rsum w fun i => e i * e i

private theorem mass_nonneg (e : Nat → Int) (k : Nat) : 0 ≤ mass e k :=
    rsum_nonneg k fun _ _ => by omega

private theorem energy_le_mass (e : Nat → Int) (n : Nat) : energy n e ≤ mass e n * mass e n := by
  induction n with
  | zero => simp [energy, mass]
  | succ n ih =>
    have c := Int.mul_nonneg (show (0 : Int) ≤ (e n).natAbs by omega) (mass_nonneg e n)
    have q := Int.natAbs_mul_self (a := e n)
    rw [Int.natCast_mul] at q
    change energy n e + e n * e n ≤ (mass e n + (e n).natAbs) * (mass e n + (e n).natAbs)
    grind

private theorem term_le_energy {w i : Nat} (e : Nat → Int) (hi : i < w) : e i * e i ≤ energy w e := by
  have a := rsum_mono_len (show i + 1 ≤ w by omega) (f := fun i => e i * e i) fun _ => mul_self_nonneg _
  have b := rsum_nonneg i (f := fun i => e i * e i) fun _ _ => mul_self_nonneg _
  rw [rsum_succ] at a
  unfold energy; omega

private theorem abs_of_square {a c : Int} (hc : 0 ≤ c) (h : a * a ≤ c * c) : -c ≤ a ∧ a ≤ c := by
  have := le_of_mul_self_le a c hc h
  have := le_of_mul_self_le (-a) c hc (by rwa [Int.neg_mul_neg])
  omega

/-- Mass threshold in units of `q`. Above it a block cannot increase the energy. -/
private def core (w : Nat) : Int := w * ((2 * w - 1 : Nat) * (2 * w - 1 : Nat)) * 4 ^ w

private def cap (w : Nat) : Int := core w + 2 * (w * (2 * w - 1 : Nat))

private theorem core_nonneg (w : Nat) : 0 ≤ core w :=
  Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
    (Int.le_of_lt (Int.pow_pos (by decide)))

private theorem cap_nonneg (w : Nat) : 0 ≤ cap w := by
  have a := core_nonneg w
  have b := Int.mul_nonneg (show (0 : Int) ≤ w by omega) (show (0 : Int) ≤ (2 * w - 1 : Nat) by omega)
  unfold cap; omega

private theorem energy_step {w : Nat} (hw : 0 < w) {q : Int} (hq : 0 < q) {e X B : Nat → Int}
    (hX : ∀ i, i < w → -((2 * w - 1 : Nat) : Int) ≤ X i ∧ X i ≤ (2 * w - 1 : Nat))
    (hB : ∀ i, i < w → -(((2 * w - 1 : Nat) : Int) * q) ≤ B i ∧ B i ≤ (2 * w - 1 : Nat) * q)
    {k : Nat} (hk : k ≤ w) (zero : ∀ i, i < k → B i = 0)
    (small : ∀ i, i < w → -(2 ^ k * q) ≤ 4 ^ w * B i ∧ 4 ^ w * B i ≤ 2 ^ k * q)
    (down : 4 ^ w * rsum w (fun i => e i * X i) ≤ -(2 * mass e w + 2 ^ k * (mass e w - mass e k)))
    (old : energy w e ≤ (cap w * q) * (cap w * q)) :
    energy w (fun i => e i + q * X i - B i) ≤ (cap w * q) * (cap w * q) := by
  have cpos := core_nonneg w
  have capped := cap_nonneg w
  have mpos := mass_nonneg e w
  unfold cap core at *
  generalize hD : ((2 * w - 1 : Nat) : Int) = D at *
  have Dpos : 0 < D := by omega
  have hP : (0 : Int) < 4 ^ w := Int.pow_pos (by decide)
  generalize hC : (w : Int) * (D * D) * 4 ^ w = C at *
  have expand : energy w (fun i => e i + q * X i - B i) =
    energy w e + 2 * q * rsum w (fun i => e i * X i)
      + (-2) * rsum w (fun i => e i * B i) + energy w (fun i => q * X i - B i) := by
    unfold energy
    rw [← rsum_mul, ← rsum_mul, ← rsum_add, ← rsum_add, ← rsum_add]
    exact rsum_congr w fun i _ => by grind
  have noise : energy w (fun i => q * X i - B i) ≤ w * ((2 * D * q) * (2 * D * q)) := by
    unfold energy; rw [← rsum_const w]
    refine rsum_le_rsum w fun i hi => ?_
    have x := hX i hi; have y := hB i hi
    have u := Int.mul_le_mul_of_nonneg_left x.2 (Int.le_of_lt hq)
    have l := Int.mul_le_mul_of_nonneg_left x.1 (Int.le_of_lt hq)
    have r : -(2 * D * q) ≤ q * X i - B i ∧ q * X i - B i ≤ 2 * D * q := by grind
    change (q * X i - B i) * (q * X i - B i) ≤ _
    generalize q * X i - B i = z at r ⊢
    have := Int.mul_nonneg (show 0 ≤ 2 * D * q - z by omega) (show 0 ≤ 2 * D * q + z by omega)
    grind
  have drift : -(2 ^ k * q * (mass e w - mass e k)) ≤ 4 ^ w * rsum w (fun i => e i * B i) := by
    have head : rsum k (fun i => 4 ^ w * (e i * B i)) = 0 := by
      rw [rsum_congr k (g := fun _ => 0) fun i hi => by rw [zero i hi]; omega, rsum_const, Int.mul_zero]
    have tail := rsum_tail_le hk (f := fun i => -(2 ^ k * q) * ((e i).natAbs : Int)) (g :=
      fun i => 4 ^ w * (e i * B i))
      fun i _ hi => by
        have y := small i hi
        rw [show 4 ^ w * (e i * B i) = e i * (4 ^ w * B i) by grind]
        generalize 4 ^ w * B i = z at y ⊢
        rcases Int.le_total 0 (e i) with s | s
        · have := Int.mul_le_mul_of_nonneg_left y.1 s
          rw [show ((e i).natAbs : Int) = e i by omega]; grind
        · have := Int.mul_nonneg (show 0 ≤ -e i by omega) (show 0 ≤ 2 ^ k * q - z by omega)
          rw [show ((e i).natAbs : Int) = -e i by omega]; grind
    rw [head, rsum_mul, rsum_mul, rsum_mul] at tail
    unfold mass; grind
  have new : 4 ^ w * energy w (fun i => e i + q * X i - B i) ≤
      4 ^ w * energy w e - 4 * q * mass e w + 4 * q * (C * q) := by
    have g := Int.mul_le_mul_of_nonneg_left down (show 0 ≤ 2 * q by omega)
    have n := Int.mul_le_mul_of_nonneg_left noise (Int.le_of_lt hP)
    rw [show 4 ^ w * (w * ((2 * D * q) * (2 * D * q))) = 4 * q * (C * q) by rw [← hC]; grind] at n
    rw [expand]; grind
  by_cases big : C * q ≤ mass e w
  · have := Int.mul_le_mul_of_nonneg_left big (show 0 ≤ 4 * q by omega)
    have le : 4 ^ w * energy w (fun i => e i + q * X i - B i) ≤ 4 ^ w * energy w e := by omega
    exact Int.le_trans (Int.le_of_mul_le_mul_left le hP) old
  · have sq : energy w e ≤ (C * q) * (C * q) :=
      Int.le_trans (energy_le_mass e w) (Int.mul_le_mul (by omega) (by omega) mpos (by omega))
    have g : 2 * q * rsum w (fun i => e i * X i) + (-2) * rsum w (fun i => e i * B i) ≤ 0 := by
      have a := Int.mul_le_mul_of_nonneg_left down (show 0 ≤ 2 * q by omega)
      have qm := Int.mul_nonneg (Int.le_of_lt hq) mpos
      have : 4 ^ w * (2 * q * rsum w (fun i => e i * X i) + (-2) * rsum w (fun i => e i * B i)) ≤
        4 ^ w * 0 := by grind
      exact Int.le_of_mul_le_mul_left this hP
    have fin : (C * q) * (C * q) + w * ((2 * D * q) * (2 * D * q)) ≤
        ((C + 2 * (w * D)) * q) * ((C + 2 * (w * D)) * q) := by
      have qq := Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt hq)
      have a := Int.mul_nonneg (Int.mul_nonneg cpos (Int.mul_nonneg (show (0 : Int) ≤
        w by omega) (Int.le_of_lt Dpos))) qq
      have ww := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ w by omega) (show (0 : Int) ≤
        w - 1 by omega))
        (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt Dpos) (Int.le_of_lt Dpos)) qq)
      grind
    rw [expand]; omega

/-! ## The controlled stream -/

private noncomputable def pick (w : Nat) (hw : 0 < w) (e : Nat → Int) (r : Row) : Nat → Bool :=
  Classical.choose (block w hw e r)

/-- The row and the scaled error at the start of block `n`. -/
private noncomputable def state (w : Nat) (hw : 0 < w) (q : Int) (P : Nat → Nat → Int) (r : Row) :
    Nat → Row × (Nat → Int)
  | 0 => (r, fun _ => 0)
  | n + 1 =>
    let z := state w hw q P r n
    let c := pick w hw z.2 z.1
    (drive z.1 c (2 * w - 1),
      fun i => z.2 i + q * rsum (2 * w - 1) (fun t => hit (drive z.1 c (t + 1)) i)
      - rsum (2 * w - 1) fun t => P i (n * (2 * w - 1) + t))

private noncomputable def stream (w : Nat) (hw : 0 < w) (q : Int) (P : Nat → Nat →
    Int) (r : Row) (v : Nat) : Row :=
  let z := state w hw q P r (v / (2 * w - 1))
  drive z.1 (pick w hw z.2 z.1) (v % (2 * w - 1))

section
variable {w : Nat} {hw : 0 < w} {q : Int} {P : Nat → Nat → Int} {r : Row}

private theorem stream_at (n t : Nat) (ht : t ≤ 2 * w - 1) : stream w hw q P r (n * (2 * w - 1) + t) =
    drive (state w hw q P r n).1 (pick w hw (state w hw q P r n).2 (state w hw q P r n).1) t := by
  unfold stream
  by_cases h : t = 2 * w - 1
  · subst h
    rw [show n * (2 * w - 1) + (2 * w - 1) = (n + 1) * (2 * w - 1) from (Nat.succ_mul n _).symm,
      Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
    rfl
  · rw [Nat.mul_comm n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]; rfl

private theorem stream_open (v : Nat) : OpenStep (stream w hw q P r v) (stream w hw q P r (v + 1)) := by
  have d := Nat.div_add_mod v (2 * w - 1)
  have m := Nat.mod_lt v (show 2 * w - 1 > 0 by omega)
  rw [Nat.mul_comm] at d
  have a := stream_at (hw := hw) (q := q) (P := P) (r :=
    r) (v / (2 * w - 1)) (v % (2 * w - 1)) (by omega)
  have b := stream_at (hw := hw) (q := q) (P := P) (r :=
    r) (v / (2 * w - 1)) (v % (2 * w - 1) + 1) (by omega)
  rw [d] at a; rw [← Nat.add_assoc, d] at b
  rw [a, b]; exact fun _ => rfl

private noncomputable def err (w : Nat) (hw : 0 < w) (q : Int) (P : Nat → Nat →
    Int) (r : Row) (v i : Nat) : Int :=
  q * rsum v (fun t => hit (stream w hw q P r (t + 1)) i) - rsum v (P i)

private theorem err_add (v t i : Nat) : err w hw q P r (v + t) i = err w hw q P r v i +
    (q * rsum t (fun u => hit (stream w hw q P r (v + (u + 1))) i) - rsum t fun u => P i (v + u)) := by
  unfold err; rw [rsum_split, rsum_split, Int.mul_add]; simp only [Nat.add_assoc]; omega

private theorem state_err (n i : Nat) : (state w hw q P r n).2 i =
    err w hw q P r (n * (2 * w - 1)) i := by
  induction n with
  | zero => simp [state, err]
  | succ n ih =>
    rw [Nat.succ_mul, err_add, ← ih,
      rsum_congr (2 * w - 1) fun u hu => by rw [stream_at n (u + 1) (by omega)]]
    simp only [state]; omega

private theorem inverseRadius_pos (hw : 0 < w) (k : Nat) : 0 < inverseRadius w k :=
  Int.mul_pos (Int.mul_pos (by omega) (Int.pow_pos (by decide))) (Int.pow_pos (by decide))

private theorem two_pow_mul_inverseRadius {k : Nat} (hk : k ≤ w) :
    2 ^ k * inverseRadius w k = ((2 * w - 1 : Nat) : Int) * 4 ^ w := by
  have v : (2 : Int) ^ k * 2 ^ k * 4 ^ (w - k) = 4 ^ w := by
    rw [← Int.mul_pow, show (2 : Int) * 2 = 4 by decide, ← Int.pow_add, show k + (w - k) = w by omega]
  unfold inverseRadius; grind

/-- A small multiple of a target bounds the target. -/
private theorem target_bounds {Z a : Int} (hZ : 0 < Z) (h : -q ≤ Z * a ∧ Z * a ≤ q) : -q ≤ a ∧ a ≤ q :=
    by
  constructor
  · by_cases s : 0 ≤ a
    · have := Int.mul_nonneg (Int.le_of_lt hZ) s; omega
    · have := Int.mul_nonneg (show 0 ≤ Z - 1 by omega) (show 0 ≤ -a by omega); grind
  · by_cases s : a ≤ 0
    · have := Int.mul_nonneg (Int.le_of_lt hZ) (show 0 ≤ -a by omega); grind
    · have := Int.mul_nonneg (show 0 ≤ Z - 1 by omega) (show 0 ≤ a by omega); grind

private theorem state_energy {k : Nat} (hk : k ≤ w) (hq : 0 < q) (zero : ∀ i v, i < k → P i v = 0)
    (room : ∀ i v, i < w → -q ≤ inverseRadius w k * P i v ∧ inverseRadius w k * P i v ≤ q) (n : Nat) :
    energy w (state w hw q P r n).2 ≤ (cap w * q) * (cap w * q) := by
  induction n with
  | zero =>
    rw [show energy w (state w hw q P r 0).2 = 0 by simp [energy, state, rsum_const]]
    exact mul_self_nonneg _
  | succ n ih =>
    have down := Classical.choose_spec (block w hw (state w hw q P r n).2 (state w hw q P r n).1)
    refine energy_step hw hq (fun i _ => ?_) (fun i hi => ?_) hk (fun i hi => ?_) (fun i hi => ?_) ?_ ih
    · exact rsum_abs_le (2 * w - 1) fun t => spin_bounds _
    · exact rsum_bounds fun t _ => target_bounds (inverseRadius_pos hw k) (room i _ hi)
    · rw [rsum_congr _ (g := fun _ => 0) fun t _ => zero i _ hi, rsum_const, Int.mul_zero]
    · have big := rsum_bounds (n := 2 * w - 1) (c := 2 ^ k * q)
        (f := fun t => ((2 * w - 1 : Nat) : Int) * 4 ^ w * P i (n * (2 * w - 1) + t)) fun t _ => by
          have nn : (0 : Int) ≤ 2 ^ k := Int.le_of_lt (Int.pow_pos (by decide))
          have a := Int.mul_le_mul_of_nonneg_left (room i (n * (2 * w - 1) + t) hi).1 nn
          have b := Int.mul_le_mul_of_nonneg_left (room i (n * (2 * w - 1) + t) hi).2 nn
          rw [← two_pow_mul_inverseRadius hk, Int.mul_assoc, ← Int.mul_neg]
          exact ⟨a, b⟩
      rw [rsum_mul] at big
      have d : 0 < ((2 * w - 1 : Nat) : Int) := by omega
      constructor <;> exact Int.le_of_mul_le_mul_left (a := ((2 * w - 1 : Nat) : Int)) (by grind) d
    · have swap : rsum w (fun i => (state w hw q P r n).2 i * rsum (2 * w - 1) fun t => hit (drive
      (state w hw q P r n).1
          (pick w hw (state w hw q P r n).2 (state w hw q P r n).1) (t + 1)) i) =
          score w (state w hw q P r n).2 (state w hw q P r n).1
            (pick w hw (state w hw q P r n).2 (state w hw q P r n).1) (2 * w - 1) := by
        unfold score dot; rw [← rsum_comm]
        exact rsum_congr w fun i _ => (rsum_mul _ _ _).symm
      rw [swap]
      have a := down 0 (by omega)
      have b := down k hk
      rw [Int.pow_zero, Int.one_mul, show mass _ 0 = 0 from rfl] at a
      unfold pick; omega

private theorem err_bound {k : Nat} (hk : k ≤ w) (hq : 0 < q) (zero : ∀ i v, i < k → P i v = 0)
    (room : ∀ i v, i < w → -q ≤ inverseRadius w k * P i v ∧ inverseRadius w k * P i v ≤ q)
    {i : Nat} (hi : i < w) (v : Nat) :
    -((cap w + 4 * w) * q) ≤ err w hw q P r v i ∧ err w hw q P r v i ≤ (cap w + 4 * w) * q := by
  have d := Nat.div_add_mod v (2 * w - 1)
  have m := Nat.mod_lt v (show 2 * w - 1 > 0 by omega)
  generalize v / (2 * w - 1) = n at d; generalize v % (2 * w - 1) = t at d m
  subst d
  rw [Nat.mul_comm, err_add, ← state_err]
  have s := abs_of_square (Int.mul_nonneg (cap_nonneg w) (Int.le_of_lt hq))
    (Int.le_trans (term_le_energy (state w hw q P r n).2 hi) (state_energy hk hq zero room n))
  have a := rsum_abs_le t fun u => spin_bounds (shiftedCone (stream w hw q P r (n * (2 * w - 1) +
    (u + 1))) i 0)
  have b := rsum_bounds (n := t) fun u _ =>
    target_bounds (inverseRadius_pos hw k) (room i (n * (2 * w - 1) + u) hi)
  have a1 := Int.mul_le_mul_of_nonneg_left a.1 (Int.le_of_lt hq)
  have a2 := Int.mul_le_mul_of_nonneg_left a.2 (Int.le_of_lt hq)
  have tw := Int.mul_le_mul_of_nonneg_right (show (t : Int) ≤ 2 * w by omega) (Int.le_of_lt hq)
  unfold hit
  constructor <;> grind

end

/-! ## A finite band -/

/-- For every width `w` and every `k ≤ w` one constant `K` serves every eastern half-row `R` and every
schedule of targets `p i t / q` that is zero in the first `k` columns and has size at most
`2^k / ((2w - 1) 4^w)` in the others. Some row agrees with `R` from site `0` eastwards, and in each of
the columns `0, …, w - 1` the lead stays within `K` of the running sum of its targets, at every tick. -/
theorem control_suffix (w : Nat) (hw : 0 < w) (k : Nat) (hk : k ≤ w) :
    ∃ K : Nat, ∀ (R : Int → Bool) (q : Int) (p : Nat → Nat → Int), 0 < q →
    (∀ i t, i < k → p i t = 0) →
    (∀ i t, i < w → -q ≤ inverseRadius w k * p i t ∧ inverseRadius w k * p i t ≤ q) →
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧ ∀ i : Nat, i < w → ∀ n,
      -(K * q) ≤ q * lead x i n - rsum n (p i) ∧ q * lead x i n - rsum n (p i) ≤ K * q := by
  have c0 := cap_nonneg w
  refine ⟨(cap w + 6 * w).toNat, fun R q p hq zero room => ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  let P (i v : Nat) := p i (i + 1 + v)
  let s := stream w hw q P fun j => R j
  obtain ⟨x, hx⟩ := realize_stream s stream_open
  refine ⟨x, fun j hj => ?_, fun i hi n => ?_⟩
  · have := hx 0 j.toNat
    rw [show ((j.toNat : Nat) : Int) = j by omega] at this
    simpa [evol, s, stream, state, drive, show ((j.toNat : Nat) : Int) = j by omega] using this
  have near (m : Nat) (hm : m ≤ w) : -(2 * w * q) ≤ q * lead x i m - rsum m (p i) ∧
      q * lead x i m - rsum m (p i) ≤ 2 * w * q := by
    have a := rsum_abs_le m fun t => spin_bounds (evol x t i)
    have b := rsum_bounds (n := m) fun t _ => target_bounds (inverseRadius_pos hw k) (room i t hi)
    rw [← lead_eq_rsum] at a
    have a1 := Int.mul_le_mul_of_nonneg_left a.1 (Int.le_of_lt hq)
    have a2 := Int.mul_le_mul_of_nonneg_left a.2 (Int.le_of_lt hq)
    have tw := Int.mul_le_mul_of_nonneg_right (show (m : Int) ≤ w by omega) (Int.le_of_lt hq)
    constructor <;> grind
  have cq := Int.mul_nonneg c0 (Int.le_of_lt hq)
  have wq := Int.mul_nonneg (show (0 : Int) ≤ w by omega) (Int.le_of_lt hq)
  by_cases h : n ≤ i
  · have := near n (by omega)
    constructor <;> grind
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n by omega)
    have a := near (i + 1) (by omega)
    have b := err_bound (hw := hw) (r := fun j => R j) (P := P) hk hq (fun i v h => zero i _ h)
      (fun i v h => room i _ h) hi m
    have e : lead x i (i + 1 + m) - lead x i (i + 1) = rsum m fun t => hit (s (t + 1)) i := by
      rw [lead_window]
      exact rsum_congr m fun t _ => by
        rw [hx, show i + 1 + t = t + 1 + i by omega]
        exact congrArg spinValP2 (ray_stream stream_open (t + 1) i 0)
    rw [rsum_split]
    change -_ ≤ q * rsum m (fun t => hit (s (t + 1)) i) - _ ∧
      q * rsum m (fun t => hit (s (t + 1)) i) - _ ≤ _ at b
    rw [← e] at b
    constructor <;> grind

/-- The case `k = 0`: every column of the band follows its own targets of size at most
`1 / ((2w - 1) 4^w)`. -/
theorem control (w : Nat) (hw : 0 < w) :
    ∃ K : Nat, ∀ (R : Int → Bool) (q : Int) (p : Nat → Nat → Int), 0 < q →
    (∀ i t, i < w → -q ≤ inverseRadius w 0 * p i t ∧ inverseRadius w 0 * p i t ≤ q) →
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧ ∀ i : Nat, i < w → ∀ n,
      -(K * q) ≤ q * lead x i n - rsum n (p i) ∧ q * lead x i n - rsum n (p i) ≤ K * q := by
  obtain ⟨K, h⟩ := control_suffix w hw 0 (by omega)
  exact ⟨K, fun R q p hq room => h R q p hq (fun i t hi => by omega) room⟩

/-! ## The center alone -/

private theorem soloRadius_eq (r : Nat) : soloRadius r = inverseRadius (2 * r + 1) r := by
  unfold soloRadius inverseRadius
  rw [show (((2 * (2 * r + 1) - 1 : Nat)) : Int) = 4 * (r : Int) + 1 by omega, show 2 * r + 1 - r =
    r + 1 by omega,
    Int.pow_succ, show (8 : Int) = 4 * 2 by decide, Int.mul_pow]
  grind

private theorem soloRadius_pos (r : Nat) : 0 < soloRadius r :=
  soloRadius_eq r ▸ inverseRadius_pos (by omega) r

/-- Moving a row by `r` sites moves its leads. -/
private theorem lead_shift (y : Int → Bool) (r : Nat) (i : Int) (n : Nat) :
    lead (fun j => y (j + r)) i n = lead y (i + r) n := by
  unfold lead
  simp only [Rule30ZeroBoundaryBarriers.evol_shift_all (x := fun j => y (j + r)) (x' := y) (d :=
    r) fun _ => rfl]

/-- For every radius `r` one constant `K` serves every row `R` given from site `-r` eastwards and every
sequence `e` of steps `-1`, `0` and `1`. The center's lead follows the running sum of the steps divided
by `4 (4r + 1) 8^r`, while the leads of the other columns within `r` stay at most `K` for all time. -/
theorem follow_alone (r : Nat) : ∃ K : Nat, ∀ (R : Int → Bool) (e : Nat → Int),
    (∀ t, -1 ≤ e t ∧ e t ≤ 1) →
    ∃ x : Int → Bool, (∀ j, -(r : Int) ≤ j → x j = R j) ∧
    (∀ n, -(K : Int) ≤ soloRadius r * lead x 0 n - rsum n e ∧
      soloRadius r * lead x 0 n - rsum n e ≤ K) ∧
    ∀ i : Int, -(r : Int) ≤ i → i ≤ r → i ≠ 0 → ∀ n, -(K : Int) ≤ lead x i n ∧ lead x i n ≤ K := by
  obtain ⟨K, control⟩ := control_suffix (2 * r + 1) (by omega) r (by omega)
  have Z := soloRadius_pos r
  refine ⟨(soloRadius r).toNat * K + K, fun R e he => ?_⟩
  obtain ⟨y, right, close⟩ :=
    control (fun j => R (j - r)) (soloRadius r) (fun i t => if i = r then e t else 0) Z
    (fun i t hi => ite_eq_right (by omega))
    (fun i t _ => by
      rw [← soloRadius_eq]
      split
      · have a := Int.mul_le_mul_of_nonneg_left (he t).1 (Int.le_of_lt Z)
        have b := Int.mul_le_mul_of_nonneg_left (he t).2 (Int.le_of_lt Z)
        omega
      · omega)
  have big := Int.mul_nonneg (show (0 : Int) ≤ K by omega) (Int.le_of_lt Z)
  have cast : (((soloRadius r).toNat * K + K : Nat) : Int) = K * soloRadius r + K := by
    rw [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt Z), Int.mul_comm]
  rw [cast]
  refine ⟨fun j => y (j + r), fun j hj => ?_, fun n => ?_, fun i lo hi ne n => ?_⟩
  · simpa using right (j + r) (by omega)
  · have := close r (by omega) n
    simp only [ite_true] at this
    rw [lead_shift, Int.zero_add]
    change _ ≤ soloRadius r * lead y r n - rsum n e ∧ soloRadius r * lead y r n - rsum n e ≤ _ at this
    omega
  · have := close (i + r).toNat (by omega) n
    rw [lead_shift]
    simp only [show ¬ (i + r).toNat = r by omega, ite_false, rsum_const,
      show (((i + r).toNat : Nat) : Int) = i + r by omega] at this
    generalize lead y (i + r) n = S at this ⊢
    constructor
    · by_cases h : -(K : Int) ≤ S
      · omega
      · have := Int.mul_pos (show 0 < -(K : Int) - S by omega) Z; grind
    · by_cases h : S ≤ K
      · omega
      · have := Int.mul_pos (show 0 < S - (K : Int) by omega) Z; grind

/-- For every radius `r` the center can lead by `n / (4 (4r + 1) 8^r)` for ever, within a constant,
beside `2r` neighbors with bounded leads. -/
theorem isolated (r : Nat) : ∃ K : Nat, ∀ R : Int → Bool, ∃ x : Int → Bool,
    (∀ j, -(r : Int) ≤ j → x j = R j) ∧
    (∀ n : Nat, -(K : Int) ≤ soloRadius r * lead x 0 n - n ∧ soloRadius r * lead x 0 n - n ≤ K) ∧
    ∀ i : Int, -(r : Int) ≤ i → i ≤ r → i ≠ 0 → ∀ n, -(K : Int) ≤ lead x i n ∧ lead x i n ≤ K := by
  obtain ⟨K, h⟩ := follow_alone r
  refine ⟨K, fun R => ?_⟩
  obtain ⟨x, a, b, c⟩ := h R (fun _ => 1) (fun _ => by omega)
  exact ⟨x, a, fun n => by have := b n; rwa [rsum_const, Int.mul_one] at this, c⟩

/-- Alternating steps, constant on each interval from `4^k` to `4^(k+1)`. -/
private def sway (t : Nat) : Int := if (Nat.log2 t / 2) % 2 = 0 then 1 else -1

private theorem sway_block {k t : Nat} (lo : 4 ^ k ≤ t) (hi : t < 4 ^ (k + 1)) :
    sway t = if k % 2 = 0 then 1 else -1 := by
  rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul] at lo hi
  have two : 0 < 2 ^ (2 * k) := Nat.pow_pos (by decide)
  have a := (Nat.le_log2 (by omega)).2 lo
  have b := (Nat.log2_lt (by omega)).2 hi
  unfold sway; rw [show Nat.log2 t / 2 = k by omega]

/-- For every radius `r` the center can have no limiting density beside `2r` neighbors with bounded
leads: at `n = 4^(k+1)` its lead is at least about `n / (8 (4r + 1) 8^r)`, positive for even `k` and
negative for odd `k`. -/
theorem restless (r : Nat) : ∃ K : Nat, ∀ R : Int → Bool, ∃ x : Int → Bool,
    (∀ j, -(r : Int) ≤ j → x j = R j) ∧
    (∀ k : Nat, (4 : Int) ^ (k + 1) - K ≤
      (if k % 2 = 0 then 1 else -1) * (2 * soloRadius r * lead x 0 (4 ^ (k + 1)))) ∧
    ∀ i : Int, -(r : Int) ≤ i → i ≤ r → i ≠ 0 → ∀ n, -(K : Int) ≤ lead x i n ∧ lead x i n ≤ K := by
  obtain ⟨K, h⟩ := follow_alone r
  have unit : ∀ t, -1 ≤ sway t ∧ sway t ≤ 1 := fun t => by unfold sway; split <;> omega
  refine ⟨2 * K, fun R => ?_⟩
  obtain ⟨x, a, b, c⟩ := h R sway unit
  refine ⟨x, a, fun k => ?_, fun i lo hi ne n => by have := c i lo hi ne n; omega⟩
  have b := b (4 ^ (k + 1))
  have early := rsum_abs_le (4 ^ k) unit
  have split : rsum (4 ^ (k + 1)) sway = rsum (4 ^ k) sway + (3 * 4 ^ k : Nat) * (if k % 2 =
    0 then 1 else -1) := by
    rw [show 4 ^ (k + 1) = 4 ^ k + 3 * 4 ^ k by rw [Nat.pow_succ]; omega, rsum_split, ← rsum_const]
    congr 1
    exact rsum_congr _ fun t ht => sway_block (by omega) (by rw [Nat.pow_succ]; omega)
  have cast : ((4 ^ k : Nat) : Int) = 4 ^ k := by simp
  have p : (0 : Int) < 4 ^ k := Int.pow_pos (by decide)
  rw [split] at b
  rw [Int.pow_succ]
  generalize lead x 0 (4 ^ (k + 1)) = S at b ⊢
  split at b <;> rename_i h <;> simp only [h, ite_true, ite_false] <;> grind

/-! ## A widening band -/

/-- The constant of `control` for the band of radius `r`. -/
private noncomputable def slack (r : Nat) : Nat := Classical.choose (control (2 * r + 1) (by omega))

/-- From tick `T` on, the band of radius `r` can be steered afresh. Nothing seen so far in the columns
from `-r` eastwards changes. -/
private theorem restage (y : Int → Bool) (r T : Nat) (q : Int) (hq : 0 < q) (p : Int → Nat → Int)
    (small : ∀ i t, -(r : Int) ≤ i → i ≤ r → T ≤ t →
      -q ≤ inverseRadius (2 * r + 1) 0 * p i t ∧ inverseRadius (2 * r + 1) 0 * p i t ≤ q) :
    ∃ x : Int → Bool, (∀ j, -(r : Int) ≤ j → x j = y j) ∧
      (∀ t, t ≤ T → ∀ i, -(r : Int) ≤ i → evol x t i = evol y t i) ∧
      ∀ i, -(r : Int) ≤ i → i ≤ r → ∀ n,
        -(slack r * q) ≤ q * (lead x i (T + n) - lead x i T) - rsum n (fun t => p i (T + t)) ∧
        q * (lead x i (T + n) - lead x i T) - rsum n (fun t => p i (T + t)) ≤ slack r * q := by
  obtain ⟨z, right, close⟩ := Classical.choose_spec (control (2 * r + 1) (by omega))
    (fun j => evol y T (j - r)) q (fun i t => p (i - r) (T + t)) hq
    (fun i t hi => small _ _ (by omega) (by omega) (by omega))
  obtain ⟨u, init, col, left, _⟩ :=
    Rule30GapBirthArrival.prescribe_terminal_left T (fun j => y (j - r)) z
    (fun t => evol y t (-r))
  have past : ∀ t, t ≤ T → ∀ i : Int, 0 ≤ i → evol u t i = evol y t (i - r) := by
    intro t
    induction t with
    | zero =>
      intro ht i hi
      by_cases h : i = 0
      · subst h; rw [col 0 ht, Int.zero_sub]
      · exact init i (by omega)
    | succ t ih =>
      intro ht i hi
      by_cases h : i = 0
      · subst h; rw [col _ ht, Int.zero_sub]
      · rw [evol, evol, ih (by omega) _ (by omega), ih (by omega) _ (by omega),
          ih (by omega) _ (by omega), show i - 1 - r = i - r - 1 by omega, show i + 1 - r =
            i - r + 1 by omega]
  have row : evol u T = z := by
    funext i
    by_cases h : i < 0
    · exact left i h
    · rw [past T (Nat.le_refl _) i (by omega), right i (by omega)]
  have mv (t : Nat) (i : Int) : evol (fun j => u (j + r)) t i = evol u t (i + r) :=
    (Rule30ZeroBoundaryBarriers.evol_shift_all (x := fun j => u (j + r)) (x' := u) (d :=
      r) (fun _ => rfl) t i).symm
  refine ⟨fun j => u (j + r), fun j hj => ?_, fun t ht i hi => ?_, fun i lo hi n => ?_⟩
  · have := past 0 (Nat.zero_le _) (j + r) (by omega)
    simpa [evol] using this
  · rw [mv, past t ht _ (by omega), show i + r - r = i by omega]
  · have c := close (i + r).toNat (by omega) n
    rw [lead_window, rsum_congr n fun t _ => by rw [mv, ← Rule30ZeroBoundaryBarriers.evol_restart, row]]
    rw [lead_eq_rsum] at c
    simp only [show (((i + r).toNat : Nat) : Int) = i + r by omega, show i + (r : Int) - r =
      i by omega] at c
    exact c

/-- One history for a widening band. In stage `r`, from tick `T r` to tick `T (r + 1)`, every column
within `r` of the center follows its own targets for that stage. The error made in a stage is at most
`K r`, which depends on `r` alone. -/
theorem stages : ∃ K : Nat → Nat, ∀ (T : Nat → Nat), (∀ r, T r ≤ T (r + 1)) →
    ∀ (q : Nat → Int), (∀ r, 0 < q r) → ∀ (p : Nat → Int → Nat → Int),
    (∀ (r : Nat) (i : Int) (t : Nat), -(r : Int) ≤ i → i ≤ r → T r ≤ t →
      -q r ≤ inverseRadius (2 * r + 1) 0 * p r i t ∧ inverseRadius (2 * r + 1) 0 * p r i t ≤ q r) →
    ∀ R : Int → Bool, ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧
      ∀ (r : Nat) (i : Int), -(r : Int) ≤ i → i ≤ r → ∀ n, T r + n ≤ T (r + 1) →
        -(K r * q r) ≤ q r * (lead x i (T r + n) - lead x i (T r)) - rsum n (fun t => p r i (T r + t)) ∧
        q r * (lead x i (T r + n) - lead x i (T r)) - rsum n (fun t => p r i (T r + t)) ≤ K r * q r :=
          by
  refine ⟨slack, fun T mono q hq p small R => ?_⟩
  let X : Nat → Int → Bool :=
    fun s => Nat.rec R (fun r y => Classical.choose (restage y r (T r) (q r) (hq r) (p r) (small r))) s
  have step (r : Nat) := Classical.choose_spec (restage (X r) r (T r) (q r) (hq r) (p r) (small r))
  change ∀ r, (∀ j, _ → X (r + 1) j = X r j) ∧
    (∀ t, t ≤ T r → ∀ i, _ → evol (X (r + 1)) t i = evol (X r) t i) ∧ _ at step
  have later (r d : Nat) : T r ≤ T (r + d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans ih (mono _)
  have agree (r d : Nat) : ∀ j, -(r : Int) ≤ j → X (r + d) j = X r j := by
    induction d with
    | zero => intro j _; rfl
    | succ d ih => intro j hj; rw [← Nat.add_assoc, (step (r + d)).1 j (by omega), ih j hj]
  have kept (r d : Nat) : ∀ t, t ≤ T r → ∀ i, -(r : Int) ≤ i → evol (X (r + d)) t i = evol (X r) t i :=
    by
    induction d with
    | zero => intro t _ i _; rfl
    | succ d ih =>
      intro t ht i hi
      rw [← Nat.add_assoc, (step (r + d)).2.1 t (Nat.le_trans ht (later r d)) i (by omega),
        ih t ht i hi]
  let x : Int → Bool := fun j => X j.natAbs j
  have limit (j : Int) (s : Nat) (h : j.natAbs ≤ s) : x j = X s j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (agree _ d j (by omega)).symm
  have seen (r t : Nat) (i : Int) (ht : t ≤ T r) (hi : -(r : Int) ≤ i) : evol x t i = evol (X r) t i :=
    by
    rw [← kept r (i.natAbs + t) t ht i hi]
    exact Rule30LightCone.evol_window fun j lo hi => limit j _ (by omega)
  refine ⟨x, fun j hj => ?_, fun r i lo hi n hn => ?_⟩
  · have := agree 0 j.natAbs j (by omega)
    rw [Nat.zero_add] at this; exact this
  · rw [lead_window, rsum_congr n fun t ht => by rw [seen (r + 1) (T r + t) i (by omega) (by omega)],
    ← lead_window]
    exact (step r).2.2 i lo hi n

/-! ## Prescribed lead curves -/

/-- The changes of `F` over long intervals are sublinear in the length, uniformly in the start. -/
def Flat (F : Nat → Int) : Prop :=
  ∀ M : Nat, ∃ b : Nat, ∀ t n : Nat, -((n : Int) + b) ≤ M * (F (t + n) - F t) ∧
    M * (F (t + n) - F t) ≤ (n : Int) + b

/-- One averaging length `q` makes the changes of every curve in the band small targets. -/
private theorem window (F : Int → Nat → Int) (flat : ∀ i, Flat (F i)) (r : Nat) :
    ∃ q : Nat, 0 < q ∧ ∀ i : Int, -(r : Int) ≤ i → i ≤ r → ∀ t k : Nat, k ≤ q →
      -(q : Int) ≤ inverseRadius (2 * r + 1) 0 * (F i (t + k) - F i t) ∧
      inverseRadius (2 * r + 1) 0 * (F i (t + k) - F i t) ≤ q := by
  have pos := inverseRadius_pos (show 0 < 2 * r + 1 by omega) 0
  let M := (2 * inverseRadius (2 * r + 1) 0).toNat
  have mc : (M : Int) = 2 * inverseRadius (2 * r + 1) 0 := Int.toNat_of_nonneg (by omega)
  let b (i : Int) := Classical.choose (flat i M)
  let f (j : Nat) := b ((j : Int) - r)
  refine ⟨maxTo f (2 * r) + 1, by omega, fun i lo hi t k hk => ?_⟩
  have top := le_maxTo f (2 * r) (i + r).toNat (by omega)
  rw [show f (i + r).toNat = b i from congrArg b (by omega)] at top
  have h : -((k : Int) + b i) ≤ M * (F i (t + k) - F i t) ∧
    M * (F i (t + k) - F i t) ≤ (k : Int) + b i :=
    Classical.choose_spec (flat i M) t k
  rw [mc, Int.mul_assoc] at h
  omega

/-- Following the `q`-tick changes of `f` for any length of time costs only two averaging errors. -/
private theorem smooth (f : Nat → Int) (q a n : Nat)
    (small : ∀ t k : Nat, k ≤ q → -(q : Int) ≤ f (t + k) - f t ∧ f (t + k) - f t ≤ q) :
    -(2 * (q : Int) * q) ≤ rsum n (fun t => f (a + t + q) - f (a + t)) - q * (f (a + n) - f a) ∧
      rsum n (fun t => f (a + t + q) - f (a + t)) - q * (f (a + n) - f a) ≤ 2 * (q : Int) * q := by
  have offset (t : Nat) : -((q : Int) * q) ≤ rsum q (fun u => f (t + u)) - q * f t ∧
      rsum q (fun u => f (t + u)) - q * f t ≤ (q : Int) * q := by
    have h := rsum_bounds (n := q) (f := fun u => f (t + u) + -f t) (c := q) fun u hu => by
      have := small t u (by omega); omega
    rw [rsum_add, rsum_const, Int.mul_neg] at h
    omega
  have eq := rsum_split n q fun u => f (a + u)
  rw [Nat.add_comm n q, rsum_split] at eq
  have x := offset a
  have y := offset (a + n)
  have e : rsum n (fun t => f (a + t + q) - f (a + t)) =
    rsum n (fun t => f (a + (q + t))) - rsum n fun t => f (a + t) := by
    rw [Int.sub_eq_add_neg, ← Int.neg_one_mul, ← rsum_mul, ← rsum_add]
    exact rsum_congr n fun t _ => by rw [show a + t + q = a + (q + t) by omega]; omega
  simp only [Nat.add_assoc] at eq x y e ⊢
  rw [e]
  constructor <;> grind

private theorem locate {T : Nat → Nat} (up : ∀ r, T r < T (r + 1)) {s n : Nat} (h : T s ≤ n) :
    ∃ r, s ≤ r ∧ T r ≤ n ∧ n < T (r + 1) := by
  induction n with
  | zero => exact ⟨s, Nat.le_refl _, h, by have := up s; omega⟩
  | succ n ih =>
    by_cases k : T s = n + 1
    · exact ⟨s, Nat.le_refl _, h, by have := up s; omega⟩
    · obtain ⟨r, a, b, c⟩ := ih (by omega)
      by_cases e : n + 1 < T (r + 1)
      · exact ⟨r, a, by omega, e⟩
      · exact ⟨r + 1, by omega, by omega, by have := up (r + 1); omega⟩

/-- Stage starts so late that an error of at most `B r` made in stage `r` stays `o(g)` in total, even
for a sequence that joins at a later stage `m`. -/
private theorem slow_stages (B : Nat → Int) (bp : ∀ r, 0 ≤ B r) (g : Nat →
    Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) :
    ∃ T : Nat → Nat, (∀ r, T r < T (r + 1)) ∧ ∀ (E : Nat → Int) (m : Nat),
      (∀ r, m ≤ r → ∀ k, T r + k ≤ T (r + 1) → -B r ≤ E (T r + k) - E (T r) ∧
        E (T r + k) - E (T r) ≤ B r) →
      ∀ M : Nat, ∃ N, ∀ n, N ≤ n → -(g n : Int) ≤ M * E n ∧ M * E n ≤ g n := by
  let S (r : Nat) := rsum r B
  have step (r : Nat) : S (r + 1) = S r + B r := rfl
  have nn (r : Nat) : 0 ≤ S r := rsum_nonneg r fun i _ => bp i
  let need (r : Nat) := Classical.choose (grow ((r : Int) * (r + S (r + 1))).toNat)
  obtain ⟨T, eq⟩ : ∃ T : Nat → Nat, ∀ r, T (r + 1) = T r + 1 + need (r + 1) :=
    ⟨fun r => Nat.rec 0 (fun j t => t + 1 + need (j + 1)) r, fun _ => rfl⟩
  have up (r : Nat) : T r < T (r + 1) := by rw [eq]; omega
  refine ⟨T, up, fun E m h M => ?_⟩
  have start (d : Nat) : -(E (T m)).natAbs - S (m + d) ≤ E (T (m + d)) ∧
      E (T (m + d)) ≤ (E (T m)).natAbs + S (m + d) := by
    induction d with
    | zero => simp only [Nat.add_zero]; have := nn m; omega
    | succ d ih =>
      have u := up (m + d)
      have a := h (m + d) (by omega) (T (m + d + 1) - T (m + d)) (by omega)
      rw [Nat.add_sub_of_le (Nat.le_of_lt u)] at a
      rw [← Nat.add_assoc, step]; omega
  refine ⟨T (m + M + (E (T m)).natAbs + 1), fun n hn => ?_⟩
  obtain ⟨r, hr, lo, hi⟩ := locate up hn
  have e := h r (by omega) (n - T r) (by omega)
  rw [Nat.add_sub_of_le lo] at e
  have a := start (r - m)
  rw [Nat.add_sub_of_le (show m ≤ r by omega)] at a
  have b : -((r : Int) + S (r + 1)) ≤ E n ∧ E n ≤ (r : Int) + S (r + 1) := by rw [step]; omega
  have c : need r ≤ n := by
    cases r with
    | zero => omega
    | succ r => rw [eq] at lo; omega
  have late := Classical.choose_spec (grow ((r : Int) * (r + S (r + 1))).toNat) n c
  have size := Int.mul_le_mul_of_nonneg_right (show (M : Int) ≤ r by omega)
    (show 0 ≤ (r : Int) + S (r + 1) by have := nn (r + 1); omega)
  have l := Int.mul_le_mul_of_nonneg_left b.1 (show 0 ≤ (M : Int) by omega)
  have u := Int.mul_le_mul_of_nonneg_left b.2 (show 0 ≤ (M : Int) by omega)
  rw [Int.mul_neg] at l
  omega

/-- Prescribe an integer curve `F i` for the lead of every column `i`, each with changes that are
uniformly sublinear over long intervals, the cells from the center eastwards, and any allowance `g` that
tends to infinity, however slowly. In one history the lead of every column `i` is `F i n + o(g n)`. -/
theorem track_curves (F : Int → Nat → Int) (flat : ∀ i, Flat (F i))
    (g : Nat → Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) (R : Int → Bool) :
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧
    ∀ (i : Int) (M : Nat), ∃ N, ∀ n : Nat, N ≤ n →
      -(g n : Int) ≤ M * (lead x i n - F i n) ∧ M * (lead x i n - F i n) ≤ g n := by
  obtain ⟨K, stages⟩ := stages
  let q (r : Nat) := Classical.choose (window F flat r)
  have win (r : Nat) := Classical.choose_spec (window F flat r)
  have pos (r : Nat) : 0 < (q r : Int) := by exact_mod_cast (win r).1
  obtain ⟨T, up, slow⟩ := slow_stages (fun r => K r + 2 * (q r : Int)) (fun r => by omega) g grow
  obtain ⟨x, right, fit⟩ := stages T (fun r => Nat.le_of_lt (up r)) (fun r => q r) pos
    (fun r i t => F i (t + q r) - F i t) (fun r i t lo hi _ => (win r).2 i lo hi t (q r)
      (Nat.le_refl _)) R
  refine ⟨x, right, fun i => slow (fun n => lead x i n - F i n) i.natAbs fun r hr k hk => ?_⟩
  have a := smooth (F i) (q r) (T r) k fun t j hj =>
    target_bounds (inverseRadius_pos (by omega) 0) ((win r).2 i (by omega) (by omega) t j hj)
  have b := fit r i (by omega) (by omega) k hk
  constructor <;> apply Int.le_of_mul_le_mul_left _ (pos r) <;> grind

/-! ## Any choice of leading columns -/

/-- A pace `h` that tends to infinity without ever falling, below both a quarter of `g` and half the
square root. -/
private theorem pace (g : Nat → Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) :
    ∃ h : Nat → Nat, (∀ n, 1 ≤ h n) ∧ (∀ m n, m ≤ n → h m ≤ h n) ∧ (∀ m, ∃ N, ∀ n, N ≤ n → m ≤ h n) ∧
      ∃ N, ∀ n, N ≤ n → 4 * h n ≤ g n ∧ 4 * (h n * h n) ≤ n := by
  let Safe (k n : Nat) := ∀ m, n ≤ m → 4 * k ≤ g m ∧ 4 * (k * k) ≤ m
  have eventually (k : Nat) : ∃ N, ∀ n, N ≤ n → Safe k n := by
    obtain ⟨N, hN⟩ := grow (4 * k)
    exact ⟨N + 4 * (k * k), fun n hn m hm => ⟨hN m (by omega), by omega⟩⟩
  obtain ⟨h, h0, step⟩ : ∃ h : Nat → Nat, h 0 = 1 ∧ ∀ n,
      (Safe (h n + 1) (n + 1) ∧ h (n + 1) = h n + 1) ∨ (¬ Safe (h n + 1) (n + 1) ∧ h (n + 1) = h n) :=
        by
    have pick (n k : Nat) : ∃ v, (Safe (k + 1) (n + 1) ∧ v = k + 1) ∨ (¬ Safe (k + 1) (n + 1) ∧
      v = k) := by
      by_cases s : Safe (k + 1) (n + 1)
      · exact ⟨_, .inl ⟨s, rfl⟩⟩
      · exact ⟨_, .inr ⟨s, rfl⟩⟩
    exact ⟨fun n => Nat.rec 1 (fun n k => Classical.choose (pick n k)) n, rfl,
      fun n => Classical.choose_spec (pick n _)⟩
  have up (m d : Nat) : h m ≤ h (m + d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => have := step (m + d); rw [← Nat.add_assoc]; omega
  have mono (m n : Nat) (hmn : m ≤ n) : h m ≤ h n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; exact up m d
  have reach (k : Nat) : ∃ N, k ≤ h N := by
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨L, hL⟩ := eventually (k + 1)
      have a := mono N (N + L) (by omega)
      by_cases e : k + 1 ≤ h (N + L)
      · exact ⟨_, e⟩
      · have s := step (N + L)
        rw [show h (N + L) = k by omega] at s
        rcases s with ⟨_, s⟩ | ⟨s, _⟩
        · exact ⟨_, Nat.le_of_eq s.symm⟩
        · exact absurd (hL _ (by omega)) s
  have safe (n : Nat) : h n = 1 ∨ Safe (h n) n := by
    induction n with
    | zero => exact .inl h0
    | succ n ih =>
      rcases step n with ⟨s, e⟩ | ⟨_, e⟩
      · rw [e]; exact .inr s
      · rw [e]; exact ih.imp id fun s m hm => s m (by omega)
  refine ⟨h, fun n => h0 ▸ mono 0 n (Nat.zero_le _), mono,
    fun k => (reach k).imp fun N hN n hn => Nat.le_trans hN (mono N n hn), ?_⟩
  obtain ⟨N, hN⟩ := reach 2
  exact ⟨N, fun n hn => by
    rcases safe n with e | s
    · have := mono N n hn; omega
    · exact s n (Nat.le_refl _)⟩

/-- A curve of slope `1 / h`, rounded and kept from falling. -/
private theorem slope {h : Nat → Nat} (one : ∀ n, 1 ≤ h n) (mono : ∀ m n, m ≤ n → h m ≤ h n)
    (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ h n) :
    ∃ G : Nat → Nat, G 0 = 0 ∧ (∀ n, n < h n * (G n + 1)) ∧ Flat fun n => G n := by
  obtain ⟨G, G0, step⟩ : ∃ G : Nat → Nat, G 0 = 0 ∧ ∀ n, G (n + 1) = max (G n) ((n + 1) / h (n + 1)) :=
    ⟨fun n => Nat.rec 0 (fun n v => max v ((n + 1) / h (n + 1))) n, rfl, fun _ => rfl⟩
  have low (n : Nat) : n / h n ≤ G n := by
    cases n with
    | zero => simp
    | succ n => rw [step]; exact Nat.le_max_right _ _
  have above (n : Nat) : n < h n * (G n + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ n (one n)) (Nat.mul_le_mul_left _ (Nat.succ_le_succ
      (low n)))
  have up (t n : Nat) : G t ≤ G (t + n) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [← Nat.add_assoc, step]; omega
  refine ⟨G, G0, above, fun M => ?_⟩
  obtain ⟨N, hN⟩ := grow M
  have late (t : Nat) (ht : N ≤ t) (n : Nat) : M * G (t + n) ≤ M * G t + n + M := by
    induction n with
    | zero => exact Nat.le_add_right _ _
    | succ n ih =>
      rw [← Nat.add_assoc, step]
      by_cases c : (t + n + 1) / h (t + n + 1) ≤ G (t + n)
      · rw [Nat.max_eq_left c]; omega
      · rw [Nat.max_eq_right (by omega)]
        have a := Nat.div_mul_le_self (t + n + 1) (h (t + n + 1))
        have m := mono t (t + n + 1) (by omega)
        have b := above t
        have k := hN t ht
        generalize (t + n + 1) / h (t + n + 1) = A at a ⊢
        have a' := Nat.le_trans (Nat.mul_le_mul_left A m) a
        by_cases l : A ≤ G t + 1
        · have := Nat.mul_le_mul_left M l; grind
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show G t + 1 ≤ A by omega)
          have := Nat.mul_le_mul_right d k
          grind
  refine ⟨M + M * G N, fun t n => ?_⟩
  have a := Nat.mul_le_mul_left M (up t n)
  have b : M * G (t + n) ≤ M * G t + n + M + M * G N := by
    by_cases ht : N ≤ t
    · have := late t ht n; omega
    · have c := late N (Nat.le_refl _) n
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show t + n ≤ N + n by omega)
      have := Nat.mul_le_mul_left M (up (t + n) d)
      rw [← hd] at this; omega
  rw [Int.mul_sub]
  rw [← Int.natCast_mul, ← Int.natCast_mul]
  omega

/-- Fix the cells from the center eastwards, any allowance `g` that tends to infinity, however slowly,
and a mark `-1`, `0` or `1` for each column. In one history every column marked `0` has a lead of size
at most `g n` from some tick on, every other column leads in its own direction by at least `n / g n`
from some tick on, and every column has density one half. -/
theorem everywhere (g : Nat → Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) (μ : Int → Int)
    (hμ : ∀ i, μ i = -1 ∨ μ i = 0 ∨ μ i = 1) (R : Int → Bool) :
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧
      (∀ i, μ i = 0 → ∃ N, ∀ n, N ≤ n → -(g n : Int) ≤ lead x i n ∧ lead x i n ≤ g n) ∧
      (∀ i, μ i ≠ 0 → ∃ N, ∀ n : Nat, N ≤ n → (n : Int) ≤ g n * (μ i * lead x i n)) ∧
      ∀ i, HalfDensity fun t => evol x t i := by
  obtain ⟨h, one, mono, slow, L, below⟩ := pace g grow
  obtain ⟨G, G0, above, flat⟩ := slope one mono slow
  obtain ⟨x, right, track⟩ := track_curves (fun i n => μ i * G n) (fun i M => by
    obtain ⟨b, hb⟩ := flat M
    refine ⟨b, fun t n => ?_⟩
    have := hb t n
    rcases hμ i with e | e | e <;> rw [e] <;> constructor <;> grind) h slow R
  refine ⟨x, right, fun i hi => ?_, fun i hi => ?_, fun i M _ => ?_⟩
  · obtain ⟨N, hN⟩ := track i 1
    refine ⟨N + L, fun n hn => ?_⟩
    have a := hN n (by omega)
    have b := below n (by omega)
    simp only [hi, Int.zero_mul, Int.sub_zero, Int.natCast_one, Int.one_mul] at a
    omega
  · obtain ⟨N, hN⟩ := track i 1
    refine ⟨N + L, fun n hn => ?_⟩
    have a := hN n (by omega)
    obtain ⟨b, c⟩ := below n (by omega)
    have d := above n
    have o := one n
    simp only [Int.natCast_one, Int.one_mul] at a
    have l : (G n : Int) - h n ≤ μ i * lead x i n := by
      rcases hμ i with e | e | e <;> simp [e] at a hi ⊢ <;> omega
    generalize μ i * lead x i n = v at l ⊢
    have e := Int.mul_le_mul_of_nonneg_left l (show (0 : Int) ≤ h n by omega)
    have sq := Nat.le_mul_of_pos_left (h n) o
    have f : (n : Int) ≤ 4 * (h n * v) := by
      have d' : (n : Int) < h n * (G n + 1) := by exact_mod_cast d
      have c' : 4 * ((h n : Int) * h n) ≤ n := by exact_mod_cast c
      have sq' : (h n : Int) ≤ h n * h n := by exact_mod_cast sq
      grind
    have v0 : 0 ≤ v := by
      by_cases z : 0 ≤ v
      · exact z
      · have := Int.mul_pos (show (0 : Int) < h n by omega) (show 0 < -v by omega); grind
    have := Int.mul_le_mul_of_nonneg_right (show 4 * (h n : Int) ≤ g n by omega) v0
    grind
  · obtain ⟨N, hN⟩ := track i (2 * M)
    obtain ⟨b, hb⟩ := flat (4 * M)
    refine ⟨N + L + b, fun n hn => ?_⟩
    have a := hN n (by omega)
    obtain ⟨_, c⟩ := below n (by omega)
    have sq := Nat.le_mul_of_pos_left (h n) (one n)
    have f := hb 0 n
    simp only [Nat.zero_add, G0] at f
    change M * (lead x i n).natAbs ≤ n
    have k : ((M * (lead x i n).natAbs : Nat) : Int) = ((M : Int) * lead x i n).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rcases hμ i with e | e | e <;> simp only [e] at a <;>
      (have : -(2 * (n : Int)) ≤ 2 * (M * lead x i n) ∧ 2 * (M * lead x i n) ≤ 2 * n := by
        constructor <;> grind) <;> omega

end Ruliology.CellularAutomata.Rule30ColumnControl
