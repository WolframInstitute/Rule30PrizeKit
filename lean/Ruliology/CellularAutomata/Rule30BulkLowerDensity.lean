module

public import Ruliology.CellularAutomata.Rule30BulkStationaryDensity
public import Ruliology.CellularAutomata.Rule30PaddedWords
public import Ruliology.CellularAutomata.Rule30AntitheticGreenAndTauberian
public import Ruliology.CellularAutomata.Rule30MultiStrainHealing
public import Ruliology.CellularAutomata.Rule30PairedColumnRuns
public import Ruliology.CellularAutomata.Rule30SettledRepeats
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30LocalBlackMass
public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30PeriodTwoLadder

/-!
# Lower bounds for bulk density in Rule 30 when long white runs are excluded

Companions to the ceiling of three fifths in `Rule30BulkStationaryDensity`. `B` is the number of
black cells in `K` adjacent columns over `N` ticks, from any starting age, and the bounds hold for
every initial row. A limiting density here is a lower limit as `K` and `N` both grow. Each theorem is
an explicit inequality for finite `K` and `N`, and asks that long white runs be absent from a slightly
wider rectangle and from the tick after it.

* `bulk_lower_no_white_run`: without `2r + 1` adjacent white cells (`r ≥ 2`), `B` has limiting
  density at least `3 / (r + 4)`. At `r = 2` this is one half, attained by `altZ`. No finite
  check is used.
* `bulk_lower_no_six_whites`: without six, at least `12/25`, attained by `wave25Row`.
* `bulk_lower_no_eight_whites`: without eight, at least `13/28`, attained by the ether `ether7Row`.
* `ring23_attains`: the evolution of `ring23Row` has period 138, no eleven adjacent whites and
  density `21/46`, which is below `13/28`.
* `bulk_lower_of_black_mass`: without `L`, at least a constant times `L ^ (log 3 / log 2 - 2)`, from
  the black mass about each black cell in `Rule30LocalBlackMass`.
* `paired_columns_bulk_lower`: west of two adjacent columns of a common period `P ≥ 3`, the left one
  black at least once, at least `3 / (P + 3)`. Two companions improve this for periods up to 4.
* `settled_strip_bulk_lower`: the first bound with `r = P`, so with `3 / (P + 4)`, for a rectangle
  inside a settled strip of a row with a leftmost black cell. Such a strip has a bounded width for
  each period, so this is a finite estimate and not a limit.

The first bound writes `2 B - K N` as the count of `100` less the count of `000`, up to the
boundary, and pays for the second with a quadratic potential on maximal white runs. A run of two or
more cells loses both ends at the next tick. The bounds `12/25` and `13/28` use `patch_bound`, integer
potentials on patches of two rows.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BulkLowerDensity

set_option autoImplicit false

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30ZeroBoundaryBarriers (evol_succ evol_restart evol_shift_all)
open Rule30StripCertificates (stripStep)
open Rule30PeriodTwoLadder
  (sumBelow sumBelow_congr sumBelow_append sumBelow_mul_right sumBelow_add_distrib sumBelow_const)
open Rule30ParametricStripCertificates (EncAt encAt_step encRowAt encAt_encRowAt testBit_encRowAt)
open Rule30BulkStationaryDensity
  (score pooled score_congr score_append score_upper pooled_append)
open Rule30PaddedWords (encAt_unique)
open Rule30MultiStrainHealing (altZ)
open Rule30AntitheticGreenAndTauberian (spinValP2 spin_step nullDefect)

/-- No `L` adjacent white cells occur in any row of the evolution of `x`. -/
def NoWhiteRun (x : Int → Bool) (L : Nat) : Prop :=
  ∀ (t : Nat) (i : Int), ∃ j : Nat, j < L ∧ evol x t (i + j) = true

/-- No `L` adjacent white cells occur in the `K` columns from `p` at any tick from `S` to
`S + N`. -/
def NoWhiteRunOn (x : Int → Bool) (p : Int) (S K N : Nat) (L : Nat) : Prop :=
  ∀ (t : Nat) (i : Int), S ≤ t → t ≤ S + N → p ≤ i → i + (L : Int) ≤ p + (K : Int) →
    ∃ j : Nat, j < L ∧ evol x t (i + j) = true

private theorem pooled_append_time (x : Int → Bool) (p : Int) (S K A B : Nat) :
    pooled x p S K (A + B) = pooled x p S K A + pooled x p (S + A) K B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [Nat.add_succ, pooled, pooled, ih, Nat.add_assoc]
    rw [show S + (A + B) = S + A + B by omega]

/-- A score is a sum of bits. -/
theorem score_eq_sumBelow (v : Nat → Bool) (n : Nat) :
    score v n = sumBelow (fun j => (v j).toNat) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [score, sumBelow, ih]

private theorem pooled_eq_sumBelow (x : Int → Bool) (p : Int) (S K N : Nat) :
    pooled x p S K N = sumBelow (fun u => score (fun v => evol x (S + u) (p + v)) K) N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pooled, sumBelow, ih]

/-! ### The imbalance of a rectangle -/

private def is100 (row : Int → Bool) (i : Int) : Bool :=
  row (i - 1) && !row i && !row (i + 1)

private def is000 (row : Int → Bool) (i : Int) : Bool :=
  !row (i - 1) && !row i && !row (i + 1)

private def rowCount100 (row : Int → Bool) (p : Int) (K : Nat) : Nat :=
  score (fun j => is100 row (p + j)) K

private def rowCount000 (row : Int → Bool) (p : Int) (K : Nat) : Nat :=
  score (fun j => is000 row (p + j)) K

private def count100 (x : Int → Bool) (p : Int) (S K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => count100 x p S K n + rowCount100 (evol x (S + n)) p K

private def count000 (x : Int → Bool) (p : Int) (S K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => count000 x p S K n + rowCount000 (evol x (S + n)) p K

private theorem spin_nat (b : Bool) : spinValP2 b = 2 * (b.toNat : Int) - 1 := by
  cases b <;> decide

private theorem row_imbalance_step (x : Int → Bool) (p : Int) (t K : Nat) :
    (2 * (score (fun j => evol x (t + 1) (p + j)) K : Int) - (K : Int)) +
    (2 * (score (fun j => evol x t (p + j)) K : Int) - (K : Int)) +
    spinValP2 (evol x t (p - 1)) - spinValP2 (evol x t (p + K - 1)) =
      2 * (rowCount100 (evol x t) p K : Int) - 2 * (rowCount000 (evol x t) p K : Int) := by
  induction K with
  | zero =>
    simp [score, rowCount100, rowCount000]
  | succ K ih =>
    simp only [rowCount100, rowCount000] at ih ⊢
    simp only [score]
    have hcell := spin_step x t (p + K)
    have cast (b : Bool) : (if b then (1 : Int) else 0) = b.toNat := by cases b <;> decide
    simp only [nullDefect, cast, spin_nat] at hcell
    have hsub : p + ↑(K + 1) - 1 = p + ↑K := by omega
    rw [hsub]
    simp only [is100, is000, spin_nat] at ih ⊢
    omega

/-- Exact 2D telescoping imbalance bounds on every stationary `K × N` rectangle:
`|(2 B - K N) - (C100 - C000)| ≤ K + N`. -/
private theorem bulk_imbalance_bounds (x : Int → Bool) (p : Int) (S K N : Nat) :
    (K * N : Int) + (count100 x p S K N : Int) - (count000 x p S K N : Int) -
      (K : Int) - (N : Int) ≤ 2 * (pooled x p S K N : Int) ∧
    2 * (pooled x p S K N : Int) ≤
      (K * N : Int) + (count100 x p S K N : Int) - (count000 x p S K N : Int) +
      (K : Int) + (N : Int) := by
  suffices h :
      ∃ colDiff : Int, -(N : Int) ≤ colDiff ∧ colDiff ≤ (N : Int) ∧
        2 * (pooled x p S K N : Int) - (K * N : Int) +
          ((score (fun j => evol x (S + N) (p + j)) K : Int) -
           (score (fun j => evol x S (p + j)) K : Int)) + colDiff =
        (count100 x p S K N : Int) - (count000 x p S K N : Int) by
    rcases h with ⟨cd, hcdL, hcdU, heq⟩
    have hs0 : score (fun j => evol x S (p + j)) K ≤ K := score_upper _ K
    have hsN : score (fun j => evol x (S + N) (p + j)) K ≤ K := score_upper _ K
    omega
  induction N with
  | zero =>
    refine ⟨0, by omega, by omega, ?_⟩
    simp [pooled, count100, count000]
  | succ N ih =>
    rcases ih with ⟨cd, hcdL, hcdU, heq⟩
    have hstep := row_imbalance_step x p (S + N) K
    let stepHalf : Int :=
      (spinValP2 (evol x (S + N) (p - 1)) - spinValP2 (evol x (S + N) (p + K - 1))) / 2
    have hhalf_mul : 2 * stepHalf =
        spinValP2 (evol x (S + N) (p - 1)) - spinValP2 (evol x (S + N) (p + K - 1)) := by
      dsimp only [stepHalf]
      cases evol x (S + N) (p - 1) <;> cases evol x (S + N) (p + K - 1) <;> decide
    have hhalf_bnd : -1 ≤ stepHalf ∧ stepHalf ≤ 1 := by
      dsimp only [stepHalf]
      cases evol x (S + N) (p - 1) <;> cases evol x (S + N) (p + K - 1) <;> decide
    refine ⟨cd + stepHalf, by omega, by omega, ?_⟩
    simp only [pooled, count100, count000]
    have hmul : (K : Int) * ((N + 1 : Nat) : Int) = (K : Int) * (N : Int) + (K : Int) := by
      rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
    have hSN : S + (N + 1) = (S + N) + 1 := by omega
    rw [hmul, hSN]
    omega

/-! ### The general bound: a quadratic potential on white runs -/

private def isAllFalse (row : Int → Bool) (i : Int) : Nat → Bool
  | 0 => true
  | k + 1 => !row (i + k) && isAllFalse row i k

private theorem isAllFalse_iff (row : Int → Bool) (i : Int) (k : Nat) :
    isAllFalse row i k = true ↔ ∀ j < k, row (i + j) = false := by
  induction k with
  | zero => simp [isAllFalse]
  | succ k ih =>
    simp only [isAllFalse, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨hk, hprev⟩ j hj
      by_cases hjk : j = k
      · subst hjk; exact hk
      · exact hprev j (by omega)
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

private def isWhiteRunStart (row : Int → Bool) (i : Int) (k : Nat) : Bool :=
  (decide (0 < k)) && row (i - 1) && isAllFalse row i k && row (i + k)

private theorem isWhiteRunStart_iff (row : Int → Bool) (i : Int) (k : Nat) :
    isWhiteRunStart row i k = true ↔
      0 < k ∧ row (i - 1) = true ∧ (∀ j < k, row (i + j) = false) ∧ row (i + k) = true := by
  simp only [isWhiteRunStart, Bool.and_eq_true, decide_eq_true_eq, isAllFalse_iff]
  grind

private theorem whiteRunStart_shrink (x : Int → Bool) (t : Nat) (i : Int) (k : Nat) (hk : 0 < k)
    (h : isWhiteRunStart (evol x t) i (k + 2) = true) :
    isWhiteRunStart (evol x (t + 1)) (i + 1) k = true := by
  rw [isWhiteRunStart_iff] at h ⊢
  rcases h with ⟨_, hL, hZ, hR⟩
  refine ⟨hk, ?_, ?_, ?_⟩
  · rw [show i + 1 - 1 = i by omega, evol_succ]
    have h0 := hZ 0 (by omega)
    have h1 := hZ 1 (by omega)
    simp only [Int.ofNat_zero, Int.add_zero] at h0
    simp only [Int.ofNat_one] at h1
    rw [hL, h0, h1]; rfl
  · intro j hj
    rw [evol_succ]
    have ha := hZ j (by omega)
    have hb := hZ (j + 1) (by omega)
    have hc := hZ (j + 2) (by omega)
    rw [show i + 1 + ↑j - 1 = i + ↑j by omega,
        show i + 1 + ↑j + 1 = i + ↑(j + 2) by omega,
        show i + 1 + ↑j = i + ↑(j + 1) by omega, ha, hb, hc]
    rfl
  · rw [evol_succ]
    have ha := hZ k (by omega)
    have hb := hZ (k + 1) (by omega)
    rw [show i + 1 + ↑k - 1 = i + ↑k by omega,
        show i + 1 + ↑k + 1 = i + ↑(k + 2) by omega,
        show i + 1 + ↑k = i + ↑(k + 1) by omega, ha, hb, hR]
    rfl

private def runCount (row : Int → Bool) (p : Int) (K k : Nat) : Nat :=
  score (fun j => isWhiteRunStart row (p + j) k) K

private theorem runCount_shrink (x : Int → Bool) (p : Int) (t K k : Nat) (hk : 0 < k) :
    runCount (evol x t) p K (k + 2) ≤ runCount (evol x (t + 1)) p K k + 1 := by
  cases K with
  | zero => simp [runCount, score]
  | succ K =>
    have hmain : ∀ m : Nat, m ≤ K →
        score (fun j => isWhiteRunStart (evol x t) (p + ↑j) (k + 2)) m ≤
        score (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑(j + 1)) k) m := by
      intro m _
      induction m with
      | zero => exact Nat.le_refl 0
      | succ m ih =>
        simp only [score]
        have hstep : (isWhiteRunStart (evol x t) (p + ↑m) (k + 2)).toNat ≤
            (isWhiteRunStart (evol x (t + 1)) (p + ↑(m + 1)) k).toNat := by
          cases h0 : isWhiteRunStart (evol x t) (p + ↑m) (k + 2) with
          | false => simp
          | true =>
            have h1 := whiteRunStart_shrink x t (p + ↑m) k hk h0
            rw [show p + ↑m + 1 = p + ↑(m + 1) by omega] at h1
            rw [h1]; simp
        omega
    have hshift : score (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑(j + 1)) k) K ≤
        score (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑j) k) (K + 1) := by
      have h1 := score_append (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑j) k) 1 K
      rw [Nat.add_comm 1 K] at h1
      rw [h1]
      have hcongr : score (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑(1 + j)) k) K =
          score (fun j => isWhiteRunStart (evol x (t + 1)) (p + ↑(j + 1)) k) K := by
        apply score_congr; intro j _; rw [show p + ↑(1 + j) = p + ↑(j + 1) by omega]
      rw [hcongr]
      omega
    have hlast : (isWhiteRunStart (evol x t) (p + ↑K) (k + 2)).toNat ≤ 1 := by
      cases isWhiteRunStart (evol x t) (p + ↑K) (k + 2) <;> decide
    unfold runCount
    rw [score]
    have hle := hmain K (Nat.le_refl K)
    omega

private def weightedRuns (f : Nat → Int) (row : Int → Bool) (p : Int) (K : Nat) : Nat → Int
  | 0 => 0
  | M + 1 => weightedRuns f row p K M + f (M + 1) * (runCount row p K (M + 1) : Int)

private theorem weightedRuns_congr (f g : Nat → Int) (row : Int → Bool) (p : Int) (K M : Nat)
    (h : ∀ k, 1 ≤ k → k ≤ M → f k = g k) :
    weightedRuns f row p K M = weightedRuns g row p K M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [weightedRuns, h (M + 1) (by omega) (by omega),
      ih (fun k h1 h2 => h k h1 (by omega))]

private theorem weightedRuns_sub (f g : Nat → Int) (row : Int → Bool) (p : Int) (K M : Nat) :
    weightedRuns (fun k => f k - g k) row p K M =
      weightedRuns f row p K M - weightedRuns g row p K M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [weightedRuns, ih]
    rw [Int.sub_mul]; omega

private theorem weightedRuns_mul (c : Int) (f : Nat → Int) (row : Int → Bool)
    (p : Int) (K M : Nat) :
    weightedRuns (fun k => c * f k) row p K M = c * weightedRuns f row p K M := by
  induction M with
  | zero => simp [weightedRuns]
  | succ M ih =>
    simp only [weightedRuns, ih, Int.mul_add, Int.mul_assoc]

private theorem weightedRuns_append (f : Nat → Int) (row : Int → Bool) (p : Int) (A B M : Nat) :
    weightedRuns f row p (A + B) M =
      weightedRuns f row p A M + weightedRuns f row (p + A) B M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [weightedRuns, ih, runCount]
    rw [score_append]
    have hcongr : score (fun j => isWhiteRunStart row (p + ↑(A + j)) (M + 1)) B =
        score (fun j => isWhiteRunStart row (p + ↑A + ↑j) (M + 1)) B := by
      apply score_congr; intro j _; rw [show p + ↑(A + j) = p + ↑A + ↑j by omega]
    rw [hcongr, Int.natCast_add, Int.mul_add]
    omega

private def imbalanceWeight (k : Nat) : Int := if k ≤ 1 then 0 else (k : Int) - 3

private theorem run_decomp_exact (row : Int → Bool) (M : Nat) (L : Nat) (a : Int)
    (hno : ∀ i : Int, a ≤ i → i + (M + 1 : Int) ≤ a + (L : Int) + 1 →
      ∃ j < M + 1, row (i + j) = true)
    (hL : row (a - 1) = true) (hR : row (a + L) = true) :
    ((L : Int) - (score (fun j => row (a + j)) L : Int) =
      weightedRuns (fun k => (k : Int)) row a L M) ∧
    ((rowCount000 row a L : Int) - (rowCount100 row a L : Int) =
      weightedRuns imbalanceWeight row a L M) := by
  induction L using Nat.strongRecOn generalizing a with
  | ind L ih =>
    cases L with
    | zero =>
      have hz : ∀ (f : Nat → Int) (U : Nat), weightedRuns f row a 0 U = 0 := by
        intro f U; induction U with
        | zero => rfl
        | succ m ihm => simp [weightedRuns, runCount, score, ihm]
      simp [score, rowCount000, rowCount100, hz]
    | succ L' =>
      by_cases ha : row a = true
      · have h1 := ih L' (Nat.lt_succ_self L') (a + 1)
          (fun i hi1 hi2 => hno i (by omega) (by omega))
          (by simpa using ha)
          (by simpa [show a + 1 + ↑L' = a + ↑(L' + 1) by omega] using hR)
        have hsc : score (fun j => row (a + j)) (1 + L') =
            score (fun j => row (a + j)) 1 + score (fun j => row (a + 1 + j)) L' := by
          rw [score_append]
          congr 1; apply score_congr; intro j _; rw [show a + ↑(1 + j) = a + 1 + ↑j by omega]
        have h100 : rowCount100 row a (1 + L') =
            rowCount100 row a 1 + rowCount100 row (a + 1) L' := by
          unfold rowCount100; rw [score_append]
          congr 1; apply score_congr; intro j _; rw [show a + ↑(1 + j) = a + 1 + ↑j by omega]
        have h000 : rowCount000 row a (1 + L') =
            rowCount000 row a 1 + rowCount000 row (a + 1) L' := by
          unfold rowCount000; rw [score_append]
          congr 1; apply score_congr; intro j _; rw [show a + ↑(1 + j) = a + 1 + ↑j by omega]
        have hw1 : ∀ (f : Nat → Int) (U : Nat), weightedRuns f row a 1 U = 0 := by
          intro f U; induction U with
          | zero => rfl
          | succ m ihm =>
            simp only [weightedRuns, ihm, runCount, score, Int.ofNat_zero, Int.add_zero]
            have hfalse : isWhiteRunStart row a (m + 1) = false := by
              cases heq : isWhiteRunStart row a (m + 1) with
              | false => rfl
              | true =>
                have h0 := ((isWhiteRunStart_iff row a (m + 1)).mp heq).2.2.1 0 (by omega)
                simp only [Int.ofNat_zero, Int.add_zero] at h0
                rw [ha] at h0; cases h0
            rw [hfalse]; simp
        have ha100 : rowCount100 row a 1 = 0 := by simp [rowCount100, score, is100, ha]
        have ha000 : rowCount000 row a 1 = 0 := by simp [rowCount000, score, is000, ha]
        have ha1 : score (fun j => row (a + j)) 1 = 1 := by simp [score, ha]
        rw [show L' + 1 = 1 + L' by omega, hsc, h100, h000,
            weightedRuns_append _ row a 1 L' M, weightedRuns_append _ row a 1 L' M,
            Int.ofNat_one, hw1, hw1, ha100, ha000, ha1]
        omega
      · have haF : row a = false := Bool.eq_false_iff.mpr ha
        have hfind : ∃ k : Nat, 1 ≤ k ∧ k ≤ L' + 1 ∧ k ≤ M ∧
            (∀ j < k, row (a + j) = false) ∧ row (a + k) = true := by
          have hleast : ∀ B : Nat, (∃ j < B, row (a + j) = true) →
              ∃ k < B, (∀ j < k, row (a + j) = false) ∧ row (a + k) = true := by
            intro B
            induction B with
            | zero => rintro ⟨j, hj, _⟩; omega
            | succ B ihB =>
              intro hB
              by_cases hprev : ∃ j < B, row (a + j) = true
              · obtain ⟨k, hk, hfz, hkt⟩ := ihB hprev
                exact ⟨k, by omega, hfz, hkt⟩
              · refine ⟨B, Nat.lt_succ_self B, ?_, ?_⟩
                · intro j hj
                  cases he : row (a + j) with
                  | false => rfl
                  | true => exact False.elim (hprev ⟨j, hj, he⟩)
                · obtain ⟨j, hj, hjt⟩ := hB
                  have hjeq : j = B := by
                    by_cases hlt : j < B
                    · exact False.elim (hprev ⟨j, hlt, hjt⟩)
                    · omega
                  subst hjeq; exact hjt
          have hex : ∃ j < min (M + 1) (L' + 2), row (a + j) = true := by
            by_cases hle : M + 1 ≤ L' + 2
            · obtain ⟨j0, hj0, hjT⟩ := hno a (Int.le_refl a) (by omega)
              exact ⟨j0, by omega, hjT⟩
            · exact ⟨L' + 1, by omega, hR⟩
          obtain ⟨k, hkB, hfz, hkt⟩ := hleast (min (M + 1) (L' + 2)) hex
          have hk1 : 1 ≤ k := by
            by_cases hk0 : k = 0
            · subst hk0
              simp only [Int.ofNat_zero, Int.add_zero] at hkt
              rw [haF] at hkt; cases hkt
            · omega
          exact ⟨k, hk1, by omega, by omega, hfz, hkt⟩
        obtain ⟨k, hk1, hkL, hkM, hfz, hkt⟩ := hfind
        let rem := L' + 1 - k
        have hblk : score (fun j => row (a + j)) k = 0 := by
          have haux : ∀ m ≤ k, score (fun j => row (a + j)) m = 0 := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ihm =>
              rw [score, ihm (by omega), hfz m (by omega)]; rfl
          exact haux k (Nat.le_refl k)
        have hrun_k : ∀ f : Nat → Int, weightedRuns f row a k M = f k := by
          intro f
          have hcnt : ∀ m, 1 ≤ m → runCount row a k m = if m = k then 1 else 0 := by
            intro m hm1
            unfold runCount
            have h1 := score_append (fun j => isWhiteRunStart row (a + j) m) 1 (k - 1)
            rw [show 1 + (k - 1) = k by omega] at h1
            rw [h1]
            have hrest : ∀ u, u ≤ k - 1 →
                score (fun j => isWhiteRunStart row (a + ↑(1 + j)) m) u = 0 := by
              intro u hu
              induction u with
              | zero => rfl
              | succ u ihu =>
                rw [score, ihu (by omega)]
                have hfl : isWhiteRunStart row (a + ↑(1 + u)) m = false := by
                  cases he : isWhiteRunStart row (a + ↑(1 + u)) m with
                  | false => rfl
                  | true =>
                    have hprev := ((isWhiteRunStart_iff _ _ _).mp he).2.1
                    have hprevF := hfz u (by omega)
                    rw [show a + ↑(1 + u) - 1 = a + ↑u by omega, hprevF] at hprev
                    cases hprev
                rw [hfl]; rfl
            rw [hrest (k - 1) (Nat.le_refl _), Nat.add_zero]
            simp only [score, Int.ofNat_zero, Int.add_zero]
            by_cases hmk : m = k
            · subst hmk
              have ht : isWhiteRunStart row a m = true :=
                (isWhiteRunStart_iff row a m).mpr ⟨hk1, hL, hfz, hkt⟩
              rw [ht]; simp
            · have hf : isWhiteRunStart row a m = false := by
                cases he : isWhiteRunStart row a m with
                | false => rfl
                | true =>
                  rcases (isWhiteRunStart_iff row a m).mp he with ⟨_, _, hmz, hmt⟩
                  by_cases hlt : m < k
                  · have := hfz m hlt; rw [hmt] at this; cases this
                  · have := hmz k (by omega); rw [hkt] at this; cases this
              rw [hf]; simp [hmk]
          have hsum : ∀ B, B ≤ M → weightedRuns f row a k B = if k ≤ B then f k else 0 := by
            intro B hBM
            induction B with
            | zero =>
              simp only [weightedRuns, show ¬ (k ≤ 0) by omega, ite_false]
            | succ B ihB =>
              simp only [weightedRuns, ihB (by omega), hcnt (B + 1) (by omega)]
              by_cases hkB : B + 1 = k
              · subst hkB
                simp only [ite_true, show ¬ (B + 1 ≤ B) by omega, ite_false, Nat.le_refl]
                omega
              · simp only [hkB, ite_false]
                by_cases hle : k ≤ B
                · simp only [hle, show k ≤ B + 1 by omega, ite_true]; omega
                · simp only [hle, show ¬ (k ≤ B + 1) by omega, ite_false]; omega
          simp [hsum M (Nat.le_refl M), hkM]
        have h100_000_k :
            (rowCount000 row a k : Int) - (rowCount100 row a k : Int) = imbalanceWeight k := by
          cases k with
          | zero => omega
          | succ k1 =>
            cases k1 with
            | zero =>
              have h1t : row (a + 1) = true := by simpa using hkt
              simp [rowCount000, rowCount100, score, is000, is100, hL, haF, h1t, imbalanceWeight]
            | succ k2 =>
              have h100_eq : rowCount100 row a (k2 + 2) = 1 := by
                unfold rowCount100
                rw [show k2 + 2 = 1 + (k2 + 1) by omega, score_append]
                have h0 : score (fun j => is100 row (a + j)) 1 = 1 := by
                  have hz0 := hfz 0 (by omega)
                  have hz1 := hfz 1 (by omega)
                  simp only [Int.ofNat_zero, Int.add_zero] at hz0
                  simp only [Int.ofNat_one] at hz1
                  simp [score, is100, hL, hz0, hz1]
                have hr : ∀ u ≤ k2 + 1, score (fun j => is100 row (a + ↑(1 + j))) u = 0 := by
                  intro u hu
                  induction u with
                  | zero => rfl
                  | succ u ihu =>
                    rw [score, ihu (by omega)]
                    have hpm := hfz u (by omega)
                    have hfl : is100 row (a + ↑(1 + u)) = false := by
                      unfold is100
                      rw [show a + ↑(1 + u) - 1 = a + ↑u by omega, hpm]
                      rfl
                    rw [hfl]; rfl
                rw [h0, hr (k2 + 1) (Nat.le_refl _)]
              have h000_eq : rowCount000 row a (k2 + 2) = k2 := by
                unfold rowCount000
                rw [show k2 + 2 = 1 + k2 + 1 by omega, score_append, score_append]
                have h0 : score (fun j => is000 row (a + j)) 1 = 0 := by
                  simp [score, is000, hL]
                have hm : ∀ u ≤ k2, score (fun j => is000 row (a + ↑(1 + j))) u = u := by
                  intro u hu
                  induction u with
                  | zero => rfl
                  | succ u ihu =>
                    rw [score, ihu (by omega)]
                    have ha0 := hfz u (by omega)
                    have hb0 := hfz (u + 1) (by omega)
                    have hc0 := hfz (u + 2) (by omega)
                    have ht : is000 row (a + ↑(1 + u)) = true := by
                      unfold is000
                      rw [show a + ↑(1 + u) - 1 = a + ↑u by omega,
                          show a + ↑(1 + u) + 1 = a + ↑(u + 2) by omega,
                          show a + ↑(1 + u) = a + ↑(u + 1) by omega, ha0, hb0, hc0]
                      rfl
                    rw [ht]; rfl
                have hlast : score (fun j => is000 row (a + ↑(1 + k2 + j))) 1 = 0 := by
                  have hfl : is000 row (a + ↑(1 + k2 + 0)) = false := by
                    unfold is000
                    rw [show a + ↑(1 + k2 + 0) + 1 = a + ↑(k2 + 2) by omega, hkt]
                    simp
                  rw [score, score, hfl]; rfl
                rw [h0, hm k2 (Nat.le_refl _), hlast]; omega
              rw [h100_eq, h000_eq]
              simp only [imbalanceWeight, show ¬ (k2 + 2 ≤ 1) by omega, ite_false]
              omega
        cases hrem : rem with
        | zero =>
          have hkeq : L' + 1 = k := by omega
          rw [hkeq, hblk, hrun_k, hrun_k, h100_000_k]
          omega
        | succ rem' =>
          have hsplit3 : L' + 1 = k + (1 + rem') := by omega
          have hih := ih rem' (by omega) (a + k + 1)
            (fun i hi1 hi2 => hno i (by omega) (by omega))
            (by simpa [show a + k + 1 - 1 = a + k by omega] using hkt)
            (by simpa [show a + k + 1 + ↑rem' = a + ↑(L' + 1) by omega] using hR)
          have h1b : score (fun j => row (a + ↑k + j)) 1 = 1 := by simp [score, hkt]
          have h100b : rowCount100 row (a + ↑k) 1 = 0 := by simp [rowCount100, score, is100, hkt]
          have h000b : rowCount000 row (a + ↑k) 1 = 0 := by simp [rowCount000, score, is000, hkt]
          have hwb : ∀ (f : Nat → Int) (U : Nat), weightedRuns f row (a + ↑k) 1 U = 0 := by
            intro f U; induction U with
            | zero => rfl
            | succ m ihm =>
              simp only [weightedRuns, ihm, runCount, score, Int.ofNat_zero, Int.add_zero]
              have hfl : isWhiteRunStart row (a + ↑k) (m + 1) = false := by
                cases he : isWhiteRunStart row (a + ↑k) (m + 1) with
                | false => rfl
                | true =>
                  have h0 := ((isWhiteRunStart_iff _ _ _).mp he).2.2.1 0 (by omega)
                  simp only [Int.ofNat_zero, Int.add_zero] at h0
                  rw [hkt] at h0; cases h0
              rw [hfl]; simp
          have hsc3 : score (fun j => row (a + j)) (k + (1 + rem')) =
              score (fun j => row (a + j)) k + score (fun j => row (a + ↑k + j)) 1 +
              score (fun j => row (a + ↑k + 1 + j)) rem' := by
            rw [score_append]
            have hc1 : score (fun j => row (a + ↑(k + j))) (1 + rem') =
                score (fun j => row (a + ↑k + j)) (1 + rem') := by
              apply score_congr; intro j _; rw [show a + ↑(k + j) = a + ↑k + ↑j by omega]
            rw [hc1, score_append]
            have hc2 : score (fun j => row (a + ↑k + ↑(1 + j))) rem' =
                score (fun j => row (a + ↑k + 1 + j)) rem' := by
              apply score_congr; intro j _; rw [show a + ↑k + ↑(1 + j) = a + ↑k + 1 + ↑j by omega]
            rw [hc2, Nat.add_assoc]
          have h100_3 : rowCount100 row a (k + (1 + rem')) =
              rowCount100 row a k + rowCount100 row (a + ↑k) 1 +
              rowCount100 row (a + ↑k + 1) rem' := by
            unfold rowCount100; rw [score_append]
            have hc1 : score (fun j => is100 row (a + ↑(k + j))) (1 + rem') =
                score (fun j => is100 row (a + ↑k + j)) (1 + rem') := by
              apply score_congr; intro j _; rw [show a + ↑(k + j) = a + ↑k + ↑j by omega]
            rw [hc1, score_append]
            have hc2 : score (fun j => is100 row (a + ↑k + ↑(1 + j))) rem' =
                score (fun j => is100 row (a + ↑k + 1 + j)) rem' := by
              apply score_congr; intro j _; rw [show a + ↑k + ↑(1 + j) = a + ↑k + 1 + ↑j by omega]
            rw [hc2, Nat.add_assoc]
          have h000_3 : rowCount000 row a (k + (1 + rem')) =
              rowCount000 row a k + rowCount000 row (a + ↑k) 1 +
              rowCount000 row (a + ↑k + 1) rem' := by
            unfold rowCount000; rw [score_append]
            have hc1 : score (fun j => is000 row (a + ↑(k + j))) (1 + rem') =
                score (fun j => is000 row (a + ↑k + j)) (1 + rem') := by
              apply score_congr; intro j _; rw [show a + ↑(k + j) = a + ↑k + ↑j by omega]
            rw [hc1, score_append]
            have hc2 : score (fun j => is000 row (a + ↑k + ↑(1 + j))) rem' =
                score (fun j => is000 row (a + ↑k + 1 + j)) rem' := by
              apply score_congr; intro j _; rw [show a + ↑k + ↑(1 + j) = a + ↑k + 1 + ↑j by omega]
            rw [hc2, Nat.add_assoc]
          have hw3 : ∀ f, weightedRuns f row a (k + (1 + rem')) M =
              weightedRuns f row a k M + weightedRuns f row (a + ↑k) 1 M +
              weightedRuns f row (a + ↑k + 1) rem' M := by
            intro f
            rw [weightedRuns_append, weightedRuns_append,
                show a + ↑k + ↑(1 : Nat) = a + ↑k + 1 by omega, ← Int.add_assoc]
          rw [hsplit3, hsc3, h100_3, h000_3, hw3, hw3,
              hblk, h1b, h100b, h000b, hwb, hwb, hrun_k, hrun_k]
          omega

private def quadPot (r k : Nat) : Int :=
  if k = 0 then 0
  else if k % 2 = 0 then
    let m := k / 2
    3 * (m : Int) * ((r : Int) - m)
  else
    let m := (k - 1) / 2
    ((r : Int) - 2) + 3 * (m : Int) * ((r : Int) - 1 - m)

private theorem quadPot_nonneg (r k : Nat) (hr : 2 ≤ r) (hk : k ≤ 2 * r) :
    0 ≤ quadPot r k := by
  unfold quadPot
  split
  · omega
  · split
    · have h1 : (0 : Int) ≤ (k / 2 : Nat) := by omega
      have h2 : (0 : Int) ≤ (r : Int) - (k / 2 : Nat) := by omega
      exact Int.mul_nonneg (Int.mul_nonneg (by omega) h1) h2
    · dsimp only
      have h1 : (0 : Int) ≤ (((k - 1) / 2 : Nat) : Int) := by omega
      have h2 : (0 : Int) ≤ (r : Int) - 1 - (((k - 1) / 2 : Nat) : Int) := by omega
      have hmul : 0 ≤ 3 * (((k - 1) / 2 : Nat) : Int) *
          ((r : Int) - 1 - (((k - 1) / 2 : Nat) : Int)) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) h1) h2
      omega

private theorem quadPot_le (r k : Nat) (hr : 2 ≤ r) (hk : k ≤ 2 * r) :
    quadPot r k ≤ 3 * (r : Int) * (r : Int) := by
  unfold quadPot
  split
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  · split
    · have h1 : (k / 2 : Int) ≤ (r : Int) := by omega
      have h2 : ((r : Int) - (k / 2 : Int)) ≤ (r : Int) := by omega
      have h3 : (k / 2 : Int) * ((r : Int) - (k / 2 : Int)) ≤ (r : Int) * (r : Int) :=
        Int.mul_le_mul h1 h2 (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_left h3 (show (0 : Int) ≤ 3 by omega)
      grind
    · have h1 : ((k - 1) / 2 : Int) ≤ (r : Int) - 1 := by omega
      have h2 : ((r : Int) - 1 - ((k - 1) / 2 : Int)) ≤ (r : Int) - 1 := by omega
      have h3 : ((k - 1) / 2 : Int) * ((r : Int) - 1 - ((k - 1) / 2 : Int)) ≤
          ((r : Int) - 1) * ((r : Int) - 1) :=
        Int.mul_le_mul h1 h2 (by omega) (by omega)
      have h4 : 3 * (((r : Int) - 1) * ((r : Int) - 1)) + ((r : Int) - 2) ≤
          3 * ((r : Int) * (r : Int)) := by
        have hrr : (r : Int) ≥ 2 := by omega
        have h5 : 0 ≤ 5 * (r : Int) - 1 := by omega
        grind
      have h3' := Int.mul_le_mul_of_nonneg_left h3 (show (0 : Int) ≤ 3 by omega)
      grind

private theorem quadPot_diff (r k : Nat) (hk1 : 1 ≤ k) :
    quadPot r (k - 2) - quadPot r k =
      ((r : Int) + 1) * imbalanceWeight k - ((r : Int) - 2) * (k : Int) := by
  by_cases hk_eq1 : k = 1
  · subst hk_eq1; simp [quadPot, imbalanceWeight]
  · by_cases hk_eq2 : k = 2
    · subst hk_eq2; simp [quadPot, imbalanceWeight]; omega
    · by_cases hev : k % 2 = 0
      · have hev2 : (k - 2) % 2 = 0 := by omega
        have hdiv : (k - 2) / 2 = k / 2 - 1 := by omega
        simp only [quadPot, show k ≠ 0 by omega, show k - 2 ≠ 0 by omega, hev, hev2, ite_false,
          ite_true, imbalanceWeight, show ¬ (k ≤ 1) by omega, hdiv]
        have hcast : ((k / 2 - 1 : Nat) : Int) = (k / 2 : Int) - 1 := by omega
        have hkcast : (k : Int) = 2 * (k / 2 : Int) := by omega
        rw [hcast, hkcast]
        grind
      · have hodd2 : (k - 2) % 2 ≠ 0 := by omega
        have hdiv : (k - 2 - 1) / 2 = (k - 1) / 2 - 1 := by omega
        simp only [quadPot, show k ≠ 0 by omega, show k - 2 ≠ 0 by omega, hev, hodd2, ite_false,
          imbalanceWeight, show ¬ (k ≤ 1) by omega, hdiv]
        have hcast : (((k - 1) / 2 - 1 : Nat) : Int) = ((k - 1) / 2 : Int) - 1 := by omega
        have hkcast : (k : Int) = 2 * ((k - 1) / 2 : Int) + 1 := by omega
        rw [hcast, hkcast]
        grind

private theorem quadPot_row_step (x : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (p : Int) (t K : Nat) :
    weightedRuns (fun k => ((r : Int) + 1) * imbalanceWeight k - ((r : Int) - 2) * (k : Int))
      (evol x t) p K (2 * r) ≤
      weightedRuns (quadPot r) (evol x (t + 1)) p K (2 * r) -
      weightedRuns (quadPot r) (evol x t) p K (2 * r) +
      6 * (r : Int) * (r : Int) * (r : Int) := by
  rw [weightedRuns_congr _ (fun k => quadPot r (k - 2) - quadPot r k) _ _ _ _
    (fun k hk1 _ => (quadPot_diff r k hk1).symm)]
  rw [weightedRuns_sub]
  suffices h : weightedRuns (fun k => quadPot r (k - 2)) (evol x t) p K (2 * r) ≤
      weightedRuns (quadPot r) (evol x (t + 1)) p K (2 * r) +
      6 * (r : Int) * (r : Int) * (r : Int) by
    omega
  have hB : ∀ B : Nat, B ≤ 2 * r →
      weightedRuns (fun k => quadPot r (k - 2)) (evol x t) p K B ≤
        weightedRuns (quadPot r) (evol x (t + 1)) p K (B - 2) +
          ((B - 2 : Nat) : Int) * (3 * (r : Int) * (r : Int)) := by
    intro B hBM
    induction B with
    | zero => simp [weightedRuns]
    | succ B ihB =>
      cases B with
      | zero => simp [weightedRuns, quadPot]
      | succ B1 =>
        cases B1 with
        | zero => simp [weightedRuns, quadPot]
        | succ B2 =>
          have hprev := ihB (by omega)
          have hshrink : runCount (evol x t) p K (B2 + 3) ≤
              runCount (evol x (t + 1)) p K (B2 + 1) + 1 :=
            runCount_shrink x p t K (B2 + 1) (by omega)
          have hqp_nn := quadPot_nonneg r (B2 + 1) hr (by omega)
          have hqp_le := quadPot_le r (B2 + 1) hr (by omega)
          have h1 : quadPot r (B2 + 1) * (runCount (evol x t) p K (B2 + 3) : Int) ≤
              quadPot r (B2 + 1) * ((runCount (evol x (t + 1)) p K (B2 + 1) : Int) + 1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) hqp_nn
          have hmul : quadPot r (B2 + 1) * (runCount (evol x t) p K (B2 + 3) : Int) ≤
              quadPot r (B2 + 1) * (runCount (evol x (t + 1)) p K (B2 + 1) : Int) +
              3 * (r : Int) * (r : Int) := by
            rw [Int.mul_add, Int.mul_one] at h1; omega
          have hprev' : weightedRuns (fun k => quadPot r (k - 2)) (evol x t) p K (B2 + 2) ≤
              weightedRuns (quadPot r) (evol x (t + 1)) p K B2 +
                (B2 : Int) * (3 * (r : Int) * (r : Int)) := by
            simpa [show B2 + 1 + 1 - 2 = B2 by omega] using hprev
          change weightedRuns (fun k => quadPot r (k - 2)) (evol x t) p K (B2 + 2) +
              quadPot r (B2 + 1) * (runCount (evol x t) p K (B2 + 3) : Int) ≤
            weightedRuns (quadPot r) (evol x (t + 1)) p K B2 +
              quadPot r (B2 + 1) * (runCount (evol x (t + 1)) p K (B2 + 1) : Int) +
              ((B2 + 1 : Nat) : Int) * (3 * (r : Int) * (r : Int))
          have hcast : ((B2 + 1 : Nat) : Int) = (B2 : Int) + 1 := by omega
          rw [hcast, Int.add_mul, Int.one_mul]
          omega
  have h2r := hB (2 * r) (Nat.le_refl _)
  have hmono : ∀ A B : Nat, A ≤ B → B ≤ 2 * r →
      weightedRuns (quadPot r) (evol x (t + 1)) p K A ≤
      weightedRuns (quadPot r) (evol x (t + 1)) p K B := by
    intro A B hAB hB2r
    induction B with
    | zero =>
      have : A = 0 := by omega
      subst this; exact Int.le_refl _
    | succ B ih =>
      by_cases hA : A = B + 1
      · subst hA; exact Int.le_refl _
      · have h1 := ih (by omega) (by omega)
        simp only [weightedRuns]
        have hnn := Int.mul_nonneg (quadPot_nonneg r (B + 1) hr (by omega))
          (Int.natCast_nonneg (runCount (evol x (t + 1)) p K (B + 1)))
        omega
  have hm := hmono (2 * r - 2) (2 * r) (by omega) (Nat.le_refl _)
  have hnn : 0 ≤ 3 * (r : Int) * (r : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hbound : ((2 * r - 2 : Nat) : Int) * (3 * (r : Int) * (r : Int)) ≤
      (2 * (r : Int)) * (3 * (r : Int) * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hnn
  have h6 : (2 * (r : Int)) * (3 * (r : Int) * (r : Int)) =
      6 * (r : Int) * (r : Int) * (r : Int) := by
    grind
  omega

private theorem runCount_sum_le (row : Int → Bool) (p : Int) (K M : Nat) :
    weightedRuns (fun _ => 1) row p K M ≤ (K : Int) := by
  induction K with
  | zero =>
    have hz : ∀ m, weightedRuns (fun _ => 1) row p 0 m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp [weightedRuns, runCount, score, ihm]
    rw [hz]; omega
  | succ K ih =>
    have huniq : ∀ m1 m2, isWhiteRunStart row (p + K) m1 = true →
        isWhiteRunStart row (p + K) m2 = true → m1 = m2 := by
      intro m1 m2 h1 h2
      rcases (isWhiteRunStart_iff _ _ _).mp h1 with ⟨_, _, hz1, ht1⟩
      rcases (isWhiteRunStart_iff _ _ _).mp h2 with ⟨_, _, hz2, ht2⟩
      by_cases hlt : m1 < m2
      · have := hz2 m1 hlt; rw [ht1] at this; cases this
      · by_cases hgt : m2 < m1
        · have := hz1 m2 hgt; rw [ht2] at this; cases this
        · omega
    have h1 : ∀ B : Nat, weightedRuns (fun _ => 1) row (p + K) 1 B ≤ 1 := by
      intro B
      by_cases hex : ∃ m, 1 ≤ m ∧ m ≤ B ∧ isWhiteRunStart row (p + K) m = true
      · rcases hex with ⟨m0, hm01, hm0B, hm0T⟩
        have hsum : ∀ U, U ≤ B → weightedRuns (fun _ => 1) row (p + K) 1 U =
            if m0 ≤ U then 1 else 0 := by
          intro U hUB
          induction U with
          | zero => simp [weightedRuns, show ¬ (m0 ≤ 0) by omega]
          | succ U ihU =>
            simp only [weightedRuns, ihU (by omega), runCount, score, Int.ofNat_zero, Int.add_zero]
            by_cases hU : U + 1 = m0
            · subst hU
              simp [hm0T, show ¬ (U + 1 ≤ U) by omega]
            · have hf : isWhiteRunStart row (p + K) (U + 1) = false := by
                cases he : isWhiteRunStart row (p + K) (U + 1) with
                | false => rfl
                | true => exact False.elim (hU (huniq (U + 1) m0 he hm0T))
              rw [hf]
              by_cases hle : m0 ≤ U
              · simp [hle, show m0 ≤ U + 1 by omega]
              · simp [hle, show ¬ (m0 ≤ U + 1) by omega]
        simp [hsum B (Nat.le_refl B), hm0B]
      · have hsum : ∀ U, U ≤ B → weightedRuns (fun _ => 1) row (p + K) 1 U = 0 := by
          intro U hUB
          induction U with
          | zero => rfl
          | succ U ihU =>
            simp only [weightedRuns, ihU (by omega), runCount, score, Int.ofNat_zero, Int.add_zero]
            have hf : isWhiteRunStart row (p + K) (U + 1) = false := by
              cases he : isWhiteRunStart row (p + K) (U + 1) with
              | false => rfl
              | true => exact False.elim (hex ⟨U + 1, by omega, hUB, he⟩)
            rw [hf]; decide
        rw [hsum B (Nat.le_refl B)]; omega
    rw [weightedRuns_append (fun _ => 1) row p K 1 M]
    have := h1 M
    omega

private theorem quadPot_row_bounds (row : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (p : Int) (K : Nat) :
    0 ≤ weightedRuns (quadPot r) row p K (2 * r) ∧
    weightedRuns (quadPot r) row p K (2 * r) ≤ 3 * (r : Int) * (r : Int) * (K : Int) := by
  have haux : ∀ B ≤ 2 * r,
      0 ≤ weightedRuns (quadPot r) row p K B ∧
      weightedRuns (quadPot r) row p K B ≤
        3 * (r : Int) * (r : Int) * weightedRuns (fun _ => 1) row p K B := by
    intro B hB
    induction B with
    | zero => simp [weightedRuns]
    | succ B ih =>
      rcases ih (by omega) with ⟨h0, hU⟩
      simp only [weightedRuns]
      have hnn := quadPot_nonneg r (B + 1) hr (by omega)
      have hle := quadPot_le r (B + 1) hr (by omega)
      have hc : (0 : Int) ≤ (runCount row p K (B + 1) : Int) := Int.natCast_nonneg _
      constructor
      · have := Int.mul_nonneg hnn hc; omega
      · have hmul := Int.mul_le_mul_of_nonneg_right hle hc
        rw [Int.mul_add, Int.one_mul]; omega
  rcases haux (2 * r) (Nat.le_refl _) with ⟨h0, hU⟩
  refine ⟨h0, ?_⟩
  have hsum := runCount_sum_le row p K (2 * r)
  have hnn : 0 ≤ 3 * (r : Int) * (r : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hmul := Int.mul_le_mul_of_nonneg_left hsum hnn
  omega

private theorem row_weighted_approx_local (row : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (p : Int) (K : Nat)
    (hno : ∀ i : Int, p - (2 * r : Int) - 1 ≤ i →
      i + (2 * r + 1 : Int) ≤ p + (K : Int) + (2 * r + 1 : Int) →
      ∃ j < 2 * r + 1, row (i + j) = true) :
    ((r : Int) + 1) * ((rowCount000 row p K : Int) - (rowCount100 row p K : Int)) -
    ((r : Int) - 2) * ((K : Int) - (score (fun j => row (p + j)) K : Int)) ≤
      weightedRuns (fun k => ((r : Int) + 1) * imbalanceWeight k - ((r : Int) - 2) * (k : Int))
        row p K (2 * r) + 28 * (r : Int) * (r : Int) := by
  obtain ⟨jL, hjL, hTL⟩ := hno (p - 2 * r - 1) (by omega) (by omega)
  let dL : Nat := 2 * r - jL
  have hdL : dL ≤ 2 * r := by dsimp [dL]; omega
  have hTL' : row (p - dL - 1) = true := by
    simpa [dL, show p - ↑(2 * r - jL) - 1 = p - 2 * ↑r - 1 + ↑jL by omega] using hTL
  obtain ⟨dR, hdR_lt, hTR⟩ := hno (p + K) (by omega) (by omega)
  have hdR : dR ≤ 2 * r := by omega
  let a := p - dL
  let L := dL + K + dR
  have hdec := run_decomp_exact row (2 * r) L a
    (fun i hi1 hi2 => hno i (by dsimp [a] at hi1; omega) (by dsimp [a, L] at hi2; omega))
    (by simpa [a] using hTL')
    (by rw [show a + ↑L = p + ↑K + ↑dR by dsimp [a, L]; omega]; exact hTR)
  have hscL : score (fun j => row (a + j)) L =
      score (fun j => row (a + j)) dL + score (fun j => row (p + j)) K +
      score (fun j => row (p + ↑K + j)) dR := by
    have h1 : score (fun j => row (a + j)) (dL + K + dR) =
        score (fun j => row (a + j)) (dL + K) +
        score (fun j => row (a + ↑(dL + K) + j)) dR := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + K + j) = a + ↑(dL + K) + ↑j by omega]
    have h2 : score (fun j => row (a + j)) (dL + K) =
        score (fun j => row (a + j)) dL + score (fun j => row (a + ↑dL + j)) K := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + j) = a + ↑dL + ↑j by omega]
    rw [show L = dL + K + dR from rfl, h1, h2]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  have h100L : rowCount100 row a L =
      rowCount100 row a dL + rowCount100 row p K + rowCount100 row (p + ↑K) dR := by
    unfold rowCount100
    have h1 : score (fun j => is100 row (a + j)) (dL + K + dR) =
        score (fun j => is100 row (a + j)) (dL + K) +
        score (fun j => is100 row (a + ↑(dL + K) + j)) dR := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + K + j) = a + ↑(dL + K) + ↑j by omega]
    have h2 : score (fun j => is100 row (a + j)) (dL + K) =
        score (fun j => is100 row (a + j)) dL + score (fun j => is100 row (a + ↑dL + j)) K := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + j) = a + ↑dL + ↑j by omega]
    rw [show L = dL + K + dR from rfl, h1, h2]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  have h000L : rowCount000 row a L =
      rowCount000 row a dL + rowCount000 row p K + rowCount000 row (p + ↑K) dR := by
    unfold rowCount000
    have h1 : score (fun j => is000 row (a + j)) (dL + K + dR) =
        score (fun j => is000 row (a + j)) (dL + K) +
        score (fun j => is000 row (a + ↑(dL + K) + j)) dR := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + K + j) = a + ↑(dL + K) + ↑j by omega]
    have h2 : score (fun j => is000 row (a + j)) (dL + K) =
        score (fun j => is000 row (a + j)) dL + score (fun j => is000 row (a + ↑dL + j)) K := by
      rw [score_append]; congr 1; apply score_congr
      intro j _; rw [show a + ↑(dL + j) = a + ↑dL + ↑j by omega]
    rw [show L = dL + K + dR from rfl, h1, h2]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  let g := fun k : Nat => ((r : Int) + 1) * imbalanceWeight k - ((r : Int) - 2) * (k : Int)
  have hg_comb :
      ((r : Int) + 1) * ((rowCount000 row a L : Int) - (rowCount100 row a L : Int)) -
      ((r : Int) - 2) * ((L : Int) - (score (fun j => row (a + j)) L : Int)) =
      weightedRuns g row a L (2 * r) := by
    rw [hdec.1, hdec.2, ← weightedRuns_mul, ← weightedRuns_mul, ← weightedRuns_sub]
  have hwg_split : weightedRuns g row a L (2 * r) =
      weightedRuns g row a dL (2 * r) + weightedRuns g row p K (2 * r) +
      weightedRuns g row (p + ↑K) dR (2 * r) := by
    rw [show L = dL + K + dR from rfl, weightedRuns_append, weightedRuns_append]
    have ha1 : a + ↑dL = p := by dsimp [a]; omega
    have ha2 : a + ↑(dL + K) = p + ↑K := by dsimp [a]; omega
    rw [ha1, ha2]
  have hg_le : ∀ k, k ≤ 2 * r → g k ≤ 3 * (r : Int) + 3 := by
    intro k hk
    dsimp only [g, imbalanceWeight]
    split
    · have h1 : ((r : Int) - 2) * (k : Int) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      omega
    · have h1 : (k : Int) ≤ 2 * (r : Int) := by omega
      have h2 : 3 * (k : Int) ≤ 6 * (r : Int) := by omega
      grind
  have hwg_piece : ∀ (q : Int) (W : Nat), W ≤ 2 * r →
      weightedRuns g row q W (2 * r) ≤ (3 * (r : Int) + 3) * (2 * (r : Int)) := by
    intro q W hW
    have haux : ∀ B ≤ 2 * r, weightedRuns g row q W B ≤
        (3 * (r : Int) + 3) * weightedRuns (fun _ => 1) row q W B := by
      intro B hB
      induction B with
      | zero => simp [weightedRuns]
      | succ B ih =>
        simp only [weightedRuns]
        have h1 := ih (by omega)
        have h2 := Int.mul_le_mul_of_nonneg_right (hg_le (B + 1) (by omega))
          (Int.natCast_nonneg (runCount row q W (B + 1)))
        rw [Int.mul_add, Int.one_mul]; omega
    have hle1 := haux (2 * r) (Nat.le_refl _)
    have hsum := runCount_sum_le row q W (2 * r)
    have hmul : (3 * (r : Int) + 3) * weightedRuns (fun _ => 1) row q W (2 * r) ≤
        (3 * (r : Int) + 3) * (2 * (r : Int)) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hp1 := hwg_piece a dL hdL
  have hp2 := hwg_piece (p + ↑K) dR hdR
  have hsc_dL := score_upper (fun j => row (a + j)) dL
  have hsc_dR := score_upper (fun j => row (p + ↑K + j)) dR
  have h100_dL : rowCount100 row a dL ≤ dL := score_upper _ dL
  have h100_dR : rowCount100 row (p + ↑K) dR ≤ dR := score_upper _ dR
  have h000_dL : rowCount000 row a dL ≤ dL := score_upper _ dL
  have h000_dR : rowCount000 row (p + ↑K) dR ≤ dR := score_upper _ dR
  have hdiff1 :
      ((r : Int) + 1) * ((rowCount100 row a dL : Int) - (rowCount000 row a dL : Int)) ≤
      ((r : Int) + 1) * (2 * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdiff2 :
      ((r : Int) + 1) * ((rowCount100 row (p + ↑K) dR : Int) -
        (rowCount000 row (p + ↑K) dR : Int)) ≤
      ((r : Int) + 1) * (2 * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdiff3 : ((r : Int) - 2) * ((dL : Int) - (score (fun j => row (a + j)) dL : Int)) ≤
      ((r : Int) - 2) * (2 * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdiff4 : ((r : Int) - 2) * ((dR : Int) - (score (fun j => row (p + ↑K + j)) dR : Int)) ≤
      ((r : Int) - 2) * (2 * (r : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [hwg_split] at hg_comb
  rw [hscL, h100L, h000L] at hg_comb
  have hLcast : (L : Int) = (dL : Int) + (K : Int) + (dR : Int) := by omega
  rw [hLcast] at hg_comb
  have hbound_r : 2 * ((3 * (r : Int) + 3) * (2 * (r : Int))) +
      2 * (((r : Int) + 1) * (2 * (r : Int))) +
      2 * (((r : Int) - 2) * (2 * (r : Int))) ≤ 28 * (r : Int) * (r : Int) := by
    have hrr : (r : Int) ≥ 2 := by omega
    have h4 : 8 * (r : Int) * (r : Int) - 8 * (r : Int) ≥ 0 := by
      have := Int.mul_nonneg (show 0 ≤ 8 * (r : Int) by omega) (show 0 ≤ (r : Int) - 1 by omega)
      grind
    grind
  grind

/-- For `r ≥ 2`, without `2r + 1` adjacent white cells the limiting black density is at least
`3 / (r + 4)`. The run condition is asked of the rectangle widened by `2r + 1` columns on each
side. -/
theorem bulk_lower_no_white_run (x : Int → Bool) (r : Nat) (hr : 2 ≤ r)
    (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x (p - (2 * r : Int) - 1) S (K + 4 * r + 2) N (2 * r + 1)) :
    3 * ((K * N : Nat) : Int) ≤
      ((r : Int) + 4) * (pooled x p S K N : Int) +
      (3 * (r : Int) * (r : Int) + (r : Int) + 1) * (K : Int) +
      (6 * (r : Int) * (r : Int) * (r : Int) +
        28 * (r : Int) * (r : Int) + (r : Int) + 1) * (N : Int) := by
  have hsum : ∀ n ≤ N,
      ((r : Int) + 1) * ((count000 x p S K n : Int) - (count100 x p S K n : Int)) -
      ((r : Int) - 2) * (((K * n : Nat) : Int) - (pooled x p S K n : Int)) ≤
        weightedRuns (quadPot r) (evol x (S + n)) p K (2 * r) -
        weightedRuns (quadPot r) (evol x S) p K (2 * r) +
        (6 * (r : Int) * (r : Int) * (r : Int) + 28 * (r : Int) * (r : Int)) * (n : Int) := by
    intro n hn
    induction n with
    | zero => simp [count000, count100, pooled]
    | succ n ih =>
      have happ := row_weighted_approx_local (evol x (S + n)) r hr p K (fun i hi1 hi2 =>
        hno (S + n) i (by omega) (by omega) (by omega) (by omega))
      have hpot := quadPot_row_step x r hr p (S + n) K
      have hih := ih (by omega)
      simp only [count000, count100, pooled]
      have hmul : ((K * (n + 1) : Nat) : Int) = ((K * n : Nat) : Int) + (K : Int) := by
        rw [Nat.mul_succ]; omega
      have hSn : S + (n + 1) = (S + n) + 1 := by omega
      rw [hmul, hSn]
      grind
  have hN := hsum N (Nat.le_refl N)
  have hV0 := (quadPot_row_bounds (evol x S) r hr p K).1
  have hVN := (quadPot_row_bounds (evol x (S + N)) r hr p K).2
  have himb := (bulk_imbalance_bounds x p S K N).1
  have hmul_imb :
      ((r : Int) + 1) * (((K * N : Nat) : Int) - 2 * (pooled x p S K N : Int) -
        (K : Int) - (N : Int)) ≤
      ((r : Int) + 1) * ((count000 x p S K N : Int) - (count100 x p S K N : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  grind

/-! ### Long runs: the black mass about each black cell -/

private theorem filter_range_length_eq_score (f : Nat → Bool) (n : Nat) :
    ((List.range n).filter f).length = score f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, score]
    cases h : f n <;> simp [h]

private theorem map_range_sum_eq_sumBelow (g : Nat → Nat) (n : Nat) :
    ((List.range n).map g).sum = sumBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, sumBelow]
    simp

private theorem blackbox_eq_pooled (x : Int → Bool) (t r : Nat) (q : Int) (ht : r ≤ t) :
    Rule30LocalBlackMass.blackbox (evol x) t q r =
      pooled x (q - r) (t - r) (2 * r + 1) (2 * r + 1) := by
  unfold Rule30LocalBlackMass.blackbox
  rw [show t + r - (t - r) + 1 = 2 * r + 1 by omega, map_range_sum_eq_sumBelow, pooled_eq_sumBelow]
  have hcongr : ∀ n : Nat,
      sumBelow (fun u => ((List.range (2 * r + 1)).filter
        (fun v : Nat => evol x (t - r + u) (q - r + ↑v))).length) n =
      sumBelow (fun u => score (fun v => evol x (t - r + u) (q - r + ↑v)) (2 * r + 1)) n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [sumBelow, sumBelow, ih, filter_range_length_eq_score]
  exact hcongr (2 * r + 1)

private theorem pooled_mono_subrect (x : Int → Bool) (p q : Int) (S S' K K' N N' : Nat)
    (hS1 : S ≤ S') (hS2 : S' + N' ≤ S + N) (hp1 : p ≤ q) (hp2 : q + K' ≤ p + K) :
    pooled x q S' K' N' ≤ pooled x p S K N := by
  let dt := S' - S
  let remT := S + N - (S' + N')
  have hN : N = dt + N' + remT := by dsimp [dt, remT]; omega
  rw [hN, pooled_append_time, pooled_append_time]
  have hS' : S + dt = S' := by dsimp [dt]; omega
  rw [hS']
  let dx := (q - p).toNat
  let remX := (p + K - (q + K')).toNat
  have hK : K = dx + K' + remX := by dsimp [dx, remX]; omega
  have hcol : pooled x q S' K' N' ≤ pooled x p S' K N' := by
    rw [hK, pooled_append, pooled_append]
    have hq : p + ↑dx = q := by dsimp [dx]; omega
    rw [hq]; omega
  omega

/-- Without `L` adjacent white cells the limiting black density is at least
`3 ^ log2 L / (3 ^ 9 * L * (2 * L + 1))`. Each block of `3 L` columns and `2 L + 1` ticks contains a
square about a black cell, to which `Rule30LocalBlackMass.black_mass` applies. -/
theorem bulk_lower_of_black_mass (x : Int → Bool) (p : Int) (S K N L : Nat) (hL : 1 ≤ L)
    (hno : NoWhiteRunOn x p S K N L) :
    3 ^ (Nat.log2 L) * (K * N) ≤
      3 ^ 8 * (3 * L * (2 * L + 1)) * pooled x p S K N +
      3 ^ (Nat.log2 L) * ((2 * L + 1) * K + 3 * L * N) := by
  have htile : ∀ (S0 : Nat) (q0 : Int), S ≤ S0 → S0 + (2 * L + 1) ≤ S + N →
      p ≤ q0 → q0 + (3 * L : Int) ≤ p + (K : Int) →
      3 ^ (Nat.log2 L) ≤ 3 ^ 8 * pooled x q0 S0 (3 * L) (2 * L + 1) := by
    intro S0 q0 hS1 hS2 hq1 hq2
    obtain ⟨j, hjL, hjT⟩ :=
      hno (S0 + L) (q0 + L) (by omega) (by omega) (by omega) (by omega)
    let x0 : Int := q0 + L + j
    have hbm := Rule30LocalBlackMass.black_mass (a := evol x) (f := rule)
      (fun _ _ => rfl) rfl rfl rfl L (S0 + L) x0 (by omega) (by omega) hjT
    rw [blackbox_eq_pooled x (S0 + L) L x0 (by omega),
        show S0 + L - L = S0 by omega] at hbm
    have hsub : pooled x (x0 - L) S0 (2 * L + 1) (2 * L + 1) ≤
        pooled x q0 S0 (3 * L) (2 * L + 1) :=
      pooled_mono_subrect x q0 (x0 - L) S0 S0 (3 * L) (2 * L + 1) (2 * L + 1) (2 * L + 1)
        (Nat.le_refl _) (Nat.le_refl _) (by dsimp [x0]; omega) (by dsimp [x0]; omega)
    have hmul := Nat.mul_le_mul_left (3 ^ 8) hsub
    exact Nat.le_trans hbm hmul
  let a := K / (3 * L)
  let b := N / (2 * L + 1)
  have hrow_band : ∀ (S0 : Nat) (m : Nat), S ≤ S0 → S0 + (2 * L + 1) ≤ S + N → m ≤ a →
      m * 3 ^ (Nat.log2 L) ≤ 3 ^ 8 * pooled x p S0 (3 * L * m) (2 * L + 1) := by
    intro S0 m hS1 hS2 hm
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h3m : 3 * L * (m + 1) = 3 * L * m + 3 * L := by rw [Nat.mul_succ]
      have hbound : 3 * L * (m + 1) ≤ K := by
        have ha : 3 * L * a ≤ K := Nat.mul_div_le K (3 * L)
        have hle : 3 * L * (m + 1) ≤ 3 * L * a := Nat.mul_le_mul_left (3 * L) hm
        omega
      have h2 := htile S0 (p + ↑(3 * L * m)) hS1 hS2 (by omega) (by omega)
      rw [h3m, pooled_append, Nat.mul_add, Nat.succ_mul]
      omega
  have hgrid : ∀ n ≤ b,
      n * (a * 3 ^ (Nat.log2 L)) ≤
        3 ^ 8 * pooled x p S (3 * L * a) ((2 * L + 1) * n) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega)
      have htn : (2 * L + 1) * (n + 1) = (2 * L + 1) * n + (2 * L + 1) := by rw [Nat.mul_succ]
      have hbound : (2 * L + 1) * (n + 1) ≤ N := by
        have hb : (2 * L + 1) * b ≤ N := Nat.mul_div_le N (2 * L + 1)
        have hle : (2 * L + 1) * (n + 1) ≤ (2 * L + 1) * b := Nat.mul_le_mul_left _ hn
        omega
      have h2 := hrow_band (S + (2 * L + 1) * n) a (by omega) (by omega) (Nat.le_refl a)
      rw [htn, pooled_append_time, Nat.mul_add, Nat.succ_mul]
      omega
  have htot := hgrid b (Nat.le_refl b)
  have hsub : pooled x p S (3 * L * a) ((2 * L + 1) * b) ≤ pooled x p S K N :=
    pooled_mono_subrect x p p S S K (3 * L * a) N ((2 * L + 1) * b)
      (Nat.le_refl S) (by have hb : (2 * L + 1) * b ≤ N := Nat.mul_div_le N (2 * L + 1); omega)
      (Int.le_refl p) (by have ha : 3 * L * a ≤ K := Nat.mul_div_le K (3 * L); omega)
  have hba : b * (a * 3 ^ (Nat.log2 L)) ≤ 3 ^ 8 * pooled x p S K N :=
    Nat.le_trans htot (Nat.mul_le_mul_left (3 ^ 8) hsub)
  have hmul_ba := Nat.mul_le_mul_left (3 * L * (2 * L + 1)) hba
  have hK_eq : K = 3 * L * a + K % (3 * L) := (Nat.div_add_mod K (3 * L)).symm
  have hN_eq : N = (2 * L + 1) * b + N % (2 * L + 1) := (Nat.div_add_mod N (2 * L + 1)).symm
  have hrK : K % (3 * L) ≤ 3 * L := Nat.le_of_lt (Nat.mod_lt K (by omega))
  have hrN : N % (2 * L + 1) ≤ 2 * L + 1 := Nat.le_of_lt (Nat.mod_lt N (by omega))
  have hKN : K * N ≤ 3 * L * (2 * L + 1) * (b * a) + ((2 * L + 1) * K + 3 * L * N) := by
    have h1 : K * N = (3 * L * a) * ((2 * L + 1) * b) +
        (3 * L * a) * (N % (2 * L + 1)) + (K % (3 * L)) * N := by
      calc K * N
        _ = (3 * L * a + K % (3 * L)) * N := by rw [← hK_eq]
        _ = (3 * L * a) * N + (K % (3 * L)) * N := Nat.add_mul ..
        _ = (3 * L * a) * ((2 * L + 1) * b + N % (2 * L + 1)) + (K % (3 * L)) * N := by
              rw [← hN_eq]
        _ = (3 * L * a) * ((2 * L + 1) * b) +
              (3 * L * a) * (N % (2 * L + 1)) + (K % (3 * L)) * N := by rw [Nat.mul_add]
    have h2 : (3 * L * a) * (N % (2 * L + 1)) ≤ (2 * L + 1) * K := by
      have haK : 3 * L * a ≤ K := Nat.mul_div_le K (3 * L)
      have := Nat.mul_le_mul haK hrN
      rw [Nat.mul_comm K (2 * L + 1)] at this
      exact this
    have h3 : (K % (3 * L)) * N ≤ 3 * L * N := Nat.mul_le_mul_right N hrK
    have h4 : (3 * L * a) * ((2 * L + 1) * b) = 3 * L * (2 * L + 1) * (b * a) := by
      rw [Nat.mul_comm b a]
      grind
    omega
  have hKN3 := Nat.mul_le_mul_left (3 ^ (Nat.log2 L)) hKN
  have hrearr1 : 3 ^ (Nat.log2 L) * (3 * L * (2 * L + 1) * (b * a)) =
      3 * L * (2 * L + 1) * (b * (a * 3 ^ (Nat.log2 L))) := by grind
  have hrearr2 : 3 * L * (2 * L + 1) * (3 ^ 8 * pooled x p S K N) =
      3 ^ 8 * (3 * L * (2 * L + 1)) * pooled x p S K N := by grind
  rw [Nat.mul_add, hrearr1] at hKN3
  rw [hrearr2] at hmul_ba
  omega

/-! ### Potentials on patches of two rows -/

/-- The total of a weight `w` over the patches of two rows and `W + 1` columns whose first cell, the
upper left one, lies in the `K × N` rectangle at column `p` and tick `S`. -/
def patchSum (W : Nat) (w : Nat → Nat → Nat) (x : Int → Bool) (p : Int) (S K N : Nat) : Nat :=
  sumBelow (fun n => sumBelow (fun i => w (encRowAt x (S + n) (p + i - 1) (W + 1))
    (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) K) N

/-- Integer potentials on patches of two rows bound one weight `lhs` by another, `rhs`. A patch is a
word `r` of `W + 1` cells and the word below it, `stripStep (W + 1) a z r`, for the outside parents
`a` and `z`. `h` is charged to each word, and `g` to the two `W`-cell words that neighbouring patches
share. If the inequality holds on every patch of allowed words, then the totals over a rectangle differ
by at most the two boundary terms. -/
theorem patch_sum_bound (W T U : Nat) (lhs rhs : Nat → Nat → Nat)
    (allowed : Nat → Bool) (h : Nat → Nat) (g : Nat → Nat → Nat)
    (checked : ∀ r : Fin (2 ^ (W + 1)), allowed r.val = true → ∀ a z : Bool,
      allowed (stripStep (W + 1) a z r.val) = true →
        h (stripStep (W + 1) a z r.val) ≤ T ∧
        g (r.val / 2) (stripStep (W + 1) a z r.val / 2) ≤ U ∧
        lhs r.val (stripStep (W + 1) a z r.val) +
          h r.val + g (r.val % 2 ^ W) (stripStep (W + 1) a z r.val % 2 ^ W) ≤
        rhs r.val (stripStep (W + 1) a z r.val) +
          h (stripStep (W + 1) a z r.val) +
          g (r.val / 2) (stripStep (W + 1) a z r.val / 2))
    (x : Int → Bool) (p : Int) (S K N : Nat)
    (seen : ∀ n ≤ N, ∀ i < K, allowed (encRowAt x (S + n) (p + i - 1) (W + 1)) = true) :
    patchSum W lhs x p S K N ≤ patchSum W rhs x p S K N + T * K + U * N := by
  let row (n i : Nat) := encRowAt x (S + n) (p + i - 1) (W + 1)
  let edge (n i : Nat) := encRowAt x (S + n) (p + i - 1) W
  have enc (n i : Nat) : EncAt x (W + 1) (S + n) (p + i - 1) (row n i) := encAt_encRowAt ..
  have low (n i : Nat) : row n i % 2 ^ W = edge n i := by
    refine encAt_unique (x := x) (t := S + n) (j := p + i - 1) (K := W)
      ⟨Nat.mod_lt _ (Nat.two_pow_pos W), fun k hk => ?_⟩ (encAt_encRowAt ..)
    rw [Nat.testBit_mod_two_pow, (enc n i).2 k (by omega)]; simp [hk]
  have high (n i : Nat) : row n i / 2 = edge n (i + 1) := by
    refine encAt_unique (x := x) (t := S + n) (j := p + (i + 1 : Nat) - 1) (K := W)
      ⟨by have := (enc n i).1; rw [Nat.pow_succ] at this; omega, fun k hk => ?_⟩ (encAt_encRowAt ..)
    rw [Nat.testBit_div_two, (enc n i).2 (k + 1) (by omega)]; congr 1; omega
  have cell (n i : Nat) (hn : n < N) (hi : i < K) :
      h (row (n + 1) i) ≤ T ∧ g (edge n (i + 1)) (edge (n + 1) (i + 1)) ≤ U ∧
      lhs (row n i) (row (n + 1) i) + h (row n i) + g (edge n i) (edge (n + 1) i) ≤
        rhs (row n i) (row (n + 1) i) + h (row (n + 1) i) +
          g (edge n (i + 1)) (edge (n + 1) (i + 1)) := by
    have next := encAt_unique (encAt_step (enc n i)) (enc (n + 1) i)
    have := checked ⟨row n i, (enc n i).1⟩ (seen n (by omega) i hi) _ _ (by
      rw [next]; exact seen (n + 1) (by omega) i hi)
    simp only [next] at this
    rwa [low, low, high, high] at this
  have line (n : Nat) (hn : n < N) (k : Nat) (hk : k ≤ K) :
      sumBelow (fun i => lhs (row n i) (row (n + 1) i)) k +
        sumBelow (fun i => h (row n i)) k + g (edge n 0) (edge (n + 1) 0) ≤
      sumBelow (fun i => rhs (row n i) (row (n + 1) i)) k +
        sumBelow (fun i => h (row (n + 1) i)) k + g (edge n k) (edge (n + 1) k) := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ih =>
      have := ih (by omega); have := (cell n k hn (by omega)).2.2
      simp only [sumBelow]; omega
  rcases K with _ | K
  · simp [patchSum, sumBelow, sumBelow_const]
  have total (n : Nat) (hn : n ≤ N) :
      patchSum W lhs x p S (K + 1) n + sumBelow (fun i => h (row 0 i)) (K + 1) ≤
      patchSum W rhs x p S (K + 1) n + sumBelow (fun i => h (row n i)) (K + 1) + U * n := by
    induction n with
    | zero => simp [patchSum, sumBelow]
    | succ n ih =>
      have := ih (by omega); have := line n (by omega) (K + 1) (Nat.le_refl _)
      have := (cell n K (by omega) (by omega)).2.1
      have next (f : Nat → Nat → Nat) : patchSum W f x p S (K + 1) (n + 1) =
          patchSum W f x p S (K + 1) n + sumBelow (fun i => f (row n i) (row (n + 1) i)) (K + 1) := rfl
      rw [next, next, Nat.mul_succ]; omega
  rcases N with _ | N
  · simp [patchSum, sumBelow]
  have last (k : Nat) (hk : k ≤ K + 1) : sumBelow (fun i => h (row (N + 1) i)) k ≤ T * k := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ih =>
      have := ih (by omega); have := (cell N k (by omega) (by omega)).1
      simp only [sumBelow, Nat.mul_succ]; omega
  have := total (N + 1) (Nat.le_refl _); have := last (K + 1) (Nat.le_refl _)
  omega

theorem patchSum_const (W c : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun _ _ => c) x p S K N = c * (K * N) := by
  simp only [patchSum, sumBelow_const]
  rw [Nat.mul_comm N, Nat.mul_comm K, Nat.mul_assoc]

theorem patchSum_add (W : Nat) (f g : Nat → Nat → Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun r s => f r s + g r s) x p S K N =
      patchSum W f x p S K N + patchSum W g x p S K N := by
  simp only [patchSum, sumBelow_add_distrib]

theorem patchSum_scale (W c : Nat) (f : Nat → Nat → Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun r s => c * f r s) x p S K N = c * patchSum W f x p S K N := by
  simp only [patchSum, Nat.mul_comm c, sumBelow_mul_right]

/-- The first cells of the patches are the cells of the rectangle. -/
theorem patchSum_black (W : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun r _ => r % 2) x p S K N = pooled x p S K N := by
  rw [pooled_eq_sumBelow]
  refine sumBelow_congr _ fun n _ => ?_
  rw [score_eq_sumBelow]
  refine sumBelow_congr _ fun i _ => ?_
  have := (encAt_encRowAt x (W + 1) (S + n) (p + i - 1)).2 0 (by omega)
  rw [Nat.testBit_zero, show p + (i : Int) - 1 + 1 + (0 : Nat) = p + i by omega] at this
  rw [← this]
  rcases Nat.mod_two_eq_zero_or_one (encRowAt x (S + n) (p + i - 1) (W + 1)) with e | e <;> simp [e]

/-- Integer potentials on patches of two rows bound the black count from below. A patch is a word
`r` of `W + 1` cells and the word below it, `stripStep (W + 1) a z r`, for the outside parents `a`
and `z`. `h` is charged to each word, and `g` to the two `W`-cell words that neighbouring patches
share. Only words that satisfy `allowed` are checked, so `allowed` must hold for every word of the
padded rectangle. -/
theorem patch_bound (W P Q T U : Nat) (allowed : Nat → Bool) (h : Nat → Nat) (g : Nat → Nat → Nat)
    (checked : ∀ r : Fin (2 ^ (W + 1)), allowed r.val = true → ∀ a z : Bool,
      allowed (stripStep (W + 1) a z r.val) = true →
        h (stripStep (W + 1) a z r.val) ≤ T ∧ g (r.val / 2) (stripStep (W + 1) a z r.val / 2) ≤ U ∧
        P + h r.val + g (r.val % 2 ^ W) (stripStep (W + 1) a z r.val % 2 ^ W) ≤
          Q * (r.val % 2) + h (stripStep (W + 1) a z r.val) +
            g (r.val / 2) (stripStep (W + 1) a z r.val / 2))
    (x : Int → Bool) (p : Int) (S K N : Nat)
    (seen : ∀ n ≤ N, ∀ i < K, allowed (encRowAt x (S + n) (p + i - 1) (W + 1)) = true) :
    P * (K * N) ≤ Q * pooled x p S K N + T * K + U * N := by
  have hb := patch_sum_bound W T U (fun _ _ => P) (fun r _ => Q * (r % 2))
    allowed h g checked x p S K N seen
  rwa [patchSum_const, patchSum_scale, patchSum_black] at hb

/-- No `L` adjacent zeros among the low `W` bits of `r`. -/
def noZeroRun (W L r : Nat) : Bool :=
  (List.range (W + 1 - L)).all fun i => (r >>> i) % 2 ^ L != 0

theorem noZeroRun_of_noWhiteRunOn {x : Int → Bool} {p : Int} {S K N : Nat} (W L : Nat)
    (hno : NoWhiteRunOn x p S (K + W) N L) (n : Nat) (hn : n ≤ N) (i : Nat) (hi : i < K) :
    noZeroRun (W + 1) L (encRowAt x (S + n) (p + i - 1) (W + 1)) = true := by
  refine List.all_eq_true.mpr fun m hm => bne_iff_ne.mpr fun zero => ?_
  have hm := List.mem_range.mp hm
  obtain ⟨j, hj, black⟩ := hno (S + n) (p + i + m) (by omega) (by omega) (by omega) (by omega)
  have := congrArg (Nat.testBit · j) zero
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_encRowAt, Nat.zero_testBit, hj,
    show m + j < W + 1 by omega, decide_true, Bool.true_and] at this
  rw [show p + (i : Int) - 1 + 1 + (m + j : Nat) = p + i + m + j by omega, black] at this
  cases this

/-- The sixty-four-valued entry `i` of a table packed into words of thirty-two entries. -/
private def entry (table : Nat → Nat) (i : Nat) : Nat := (table (i / 32) >>> (6 * (i % 32))) % 64

/-- The index of a shared edge: its upper word `r` of `W` cells, and the first and last cells of the
lower word `s`. The rule fixes the rest of `s`. -/
def edgeIndex (W r s : Nat) : Nat := 4 * r + 2 * (s >>> (W - 1)) + s % 2

private def rowTable6 : Nat → Nat
  | 0 => 0x7934d579965879e79679e51179e75d79379875a78e798780
  | 1 => 0x70e71e79869a79e79579e50c79e61a79879879a5ca79b480
  | _ => 0

private def edgeTable6 : Nat → Nat
  | 0 => 0x71c7175cd5cc5565575c94927cf7cf38e38b559552200300
  | 1 => 0x69768840e40a6927d22cc2c77de7d950e50d7d475d043005
  | 2 => 0x71970d4d350f69279240f40c7d37d54433cc5d25d200030c
  | 3 => 0x55554665765365279230e3097de7d94ce4cd7d475d30c000
  | _ => 0

/-- Without six adjacent white cells, the limiting black density is at least `12/25`. `wave25Row`
attains it. -/
theorem bulk_lower_no_six_whites (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 5) N 6) :
    12 * (K * N) ≤ 25 * pooled x p S K N + 30 * K + 31 * N :=
  patch_bound 5 12 25 30 31 (noZeroRun 6 6) (entry rowTable6)
    (fun r s => entry edgeTable6 (edgeIndex 5 r s))
    (by decide +kernel) x p S K N (noZeroRun_of_noWhiteRunOn 5 6 hno)

private def rowTable8 : Nat → Nat
  | 0 => 0x9a58a4c72927cf2b22cf294ccaebb2cb2ca3cf37e1000000
  | 1 => 0xc32cf3ce9ce8a33793cb2ae4beeb66ae7cb2caf7c9ce4ca2
  | 2 => 0xc30915bf3cf2ca562dcda702c20cf3cf3ce59acca4cf2cd8
  | 3 => 0x873bddcf2921cb2cdfc9dcdecf2963c9fc9ec73754aae7da
  | 4 => 0xa5bcdfcb39e7aa8766cdccdaca7b21a5acedb2d7e7cdebc6
  | 5 => 0x5a670eca4cf1cef963aa8be6b6ecf3cf374ac2cca9c32ae1
  | 6 => 0x91dab0c70b65b2fa32cb1b73cf3cf3cf2bf2cf39219268cd
  | 7 => 0x7b2a2a8e1cddcad754cd8a1b9f3b2bcb3cb2c64cb2cb2c25
  | 8 => 0x9a4be2caccadcf3bb3c9e98bc289aecf394baaccebcb2c80
  | 9 => 0xbed92eca4cf0a1fa22c959e7a25cdfcab8e2cebca6ca9ce1
  | 10 => 0x931994cb2cefc2a756ca1c97b5ece7cf0ca2ca9965ceccde
  | 11 => 0x8ac969cb2cebbf2ce3cea994b2d925ca29cecee8a3cad89a
  | 12 => 0x9f181c965ae4cf29a1ce0909a6daaace18d7ca9ce2ca5880
  | 13 => 0x933cf2bb07a09e1852cabcadb60b29ce2960bb35d2ca9410
  | 14 => 0xc3391a79a965aae6d5cf38879e79eac56897adca60b32ad3
  | 15 => 0xcafa1dcb28d9baea17b2eca38a0c73cedce2ab2c689e98de
  | 16 => 0x9a7967c728e3b6c915cf2c97ceabb2ceccefa6d65acf3000
  | 17 => 0xc32a69ce999b9f2919cb2ceca6999fcb2965cf0cddc65ca2
  | 18 => 0xcf3bdb8a5cf2c215ebcda746c60cf3cf3cdfb33c9fcb1cd9
  | 19 => 0x72cbddcf2921b33c1cbda991c32cf3b9b8ceaecceaaae81a
  | 20 => 0xa9ccdfcb3cf3cf1a72c19c99a5ece8adc95ecb2af3cdea40
  | 21 => 0x8b370eca4cb0cae922963c27cf3c71b2ccdfcb0b23c33ba3
  | 22 => 0x95ea72cf1ba3c33a73cafbf3beebefced8239e799e8a478d
  | 23 => 0xcb3c73cb2958b2e755c59ade9b2cf3af2cb2ce6a68cf3c25
  | 24 => 0x9b3933caba61cb2972cdfc98ca8cf2cf1cdaae4ca4cb2ac0
  | 25 => 0xbed924ca5cf2caacedc959e7a25cdecaecb1cefbe2c29ce1
  | 26 => 0x9f3ce2aefbe8aa3ae5ca1887c21c24cf0ca1ce9cf3ceba13
  | 27 => 0x8ac9aacb291ec32a18caaa55cb3cb3ca2cdabb08a3cad89a
  | 28 => 0x9f17dbcb2cf3cb2cedc1db52a6dcf3ce18d4ca9bdeca5840
  | 29 => 0x933a68cf0c72ca6ca4cabc27ca8cf0ce1cf0cb2613ca6b2c
  | 30 => 0xc33ca8920a69aaea22cf3cd8caf7ddce5ce9c62ca9b73ad3
  | 31 => 0xbb3ca7cb1ce5a2e914baebe09a4c73ca7ce3c728d3cafc26
  | _ => 0

private def edgeTable8 : Nat → Nat
  | 0 => 0xa58a658606d4a68a6754b5cea1aa6648b4cd000000000000
  | 1 => 0x98c9cc7cc8205a38565553cea20a287156db5a359900f002
  | 2 => 0xa68a688856db7216115d151fa28a283891c98d67537de711
  | 3 => 0xa579d77de959a5ca5671e75e9a59a630b24999fa685401c0
  | 4 => 0xa22a6579e7de664a1645b4a4a4e88e7d779e99fa56500540
  | 5 => 0xa279a27df4dc7e069175f65ba539d34805808e4923105143
  | 6 => 0xa4da4f5c66406124675cf6cda58a5739a69a6df69e1c0081
  | 7 => 0xa54a4e58d6d99679d95062cda1895775a9a6a17a5761061c
  | 8 => 0xa58a696cf6dc85a9de51252089292348d68075a8e32802c0
  | 9 => 0x59785f7697d474d5ce18c28c8ce94b44c2c94563206d069c
  | 10 => 0x8077639e59a67da7a90041cb916a6986485a797a6869f699
  | 11 => 0x90f90e348344a68a689179208da82338034ca23a220803cf
  | 12 => 0xa65a266d86cda29a1a3de3dfa1aa2630048e85a71a240240
  | 13 => 0x5d758c68e69c4d34d359565285e84e78a61889996671b554
  | 14 => 0x9ce9ce5456427d97e88238229d09d0a24a1a6d89a3618618
  | 15 => 0xa49a4288e70768f61e71a75e9d5a2148b442a28a1d28c280
  | 16 => 0xa1d9666c06cd5da92234d34ca1fa1c8d48dd5dd5d9600600
  | 17 => 0x64d5a94684296946625db722a64a5e7978e9823819280292
  | 18 => 0x893a1b7157005124d218628691992955065aa288a460e60b
  | 19 => 0xa23a6381499d658a2976395674d75e28429151252024b3cf
  | 20 => 0x9a29a379b790a29a1a39e39fa19a254455d3a69929758758
  | 21 => 0x55554a44b4996146135195d6a65a554402cb9199a675d596
  | 22 => 0x8c88485c45c071772640f40e9da9da69668c51479f000000
  | 23 => 0xa47a408cb6c68597e785b85fa16a628197d0a69a5e28c240
  | 24 => 0xa50a5268a78b75e7df4114538e88997175d39e26df200180
  | 25 => 0xa16a566d274870c6cc28d255a619e46d459545b924149584
  | 26 => 0x80884a5c66407145692423c0a56a552d45d4a67a261c3084
  | 27 => 0xa55a4f7d89649a4a153c618d8cd80c206452a19a593c73d3
  | 28 => 0x85d790a15a524e54e56144d48a27933862d69cc862346346
  | 29 => 0xa57a1851068b5c75c13cc3cca27a2844a348962a28582242
  | 30 => 0x90988980c8608a7a5a8e379ca1ba0ea60a568d889e14514d
  | 31 => 0x9400007194927d965a3cf2cfa55a6055d3d0a60a636a269e
  | 32 => 0x91896589084f8e38da5188e9a58a2728034d9daa19000000
  | 33 => 0xa4ea4d8d09cd7167e5492492a60a602495147a87a8510552
  | 34 => 0xa27a276d47547dc7e81c4352a68a5b65e65f86389861a61d
  | 35 => 0x8a28975ce61c81b81a3d449191f90f4c2351999a6751144d
  | 36 => 0xa19a5679d79a7d47e41d535fa53a536937937e29943c068d
  | 37 => 0x82086075f8e83447166a295a8908a138038d61662420938d
  | 38 => 0x9cc9e8924a254cd4dd14734d8549a78a589b55182300034d
  | 39 => 0xa56a566d16cda68a68507510a1996268d69aa28a27003352
  | 40 => 0x9508d0914a1585789844c48d9e89d979168da666e83c734d
  | 41 => 0x7197597a581b7cf78f49c464a619e4757618357860559994
  | 42 => 0x98b9ce912a0d6134695d174fa57a56729a69965924961822
  | 43 => 0xa13a0d28140d9679d98d569c8927d130955581185134134d
  | 44 => 0xa669987907cd76776765751791e80f3033537825d800034d
  | 45 => 0x78c74d6508107517516106109a59a97d875781d8e8992652
  | 46 => 0xa0d98d70875c69f8528a275ba5ca4f61660d91e8e444c454
  | 47 => 0x7c00008a271c8d97603d1351a4fa5a4d334da65a68355351
  | 48 => 0xa1f9687cd7da55a8a26dc6db82081d71371c5dd5d9440440
  | 49 => 0xa0d96989d85e65462238f4d6a23a1d74e8a086485a58d59f
  | 50 => 0x893a1b6d56c05d25d2555655a19a2944d557a668a260e60b
  | 51 => 0xa23a6359471d698a69765958a17a2854f55c51252034d3cf
  | 52 => 0xa65a666d86cda29a1a39d39ea1aa267d3961a2992948d48d
  | 53 => 0x5d85cd7d882654d54c4124cf89f88f80d6599199a634d186
  | 54 => 0xa4e9ce95294e71772671b71aa55a5569668c51479f34d000
  | 55 => 0xa4da4090d7078597e748e492a17a6354e505a68a5d34d301
  | 56 => 0xa50a528d39d475e7df40e4508e88996134cf9e26df34d140
  | 57 => 0xa16a56691707a59a1949c464a609e49e18a23988613927cd
  | 58 => 0xa0da4f78d8076d45295d2750a1aa193556159a79668df7a0
  | 59 => 0xa55a4f54e6da9a9a1a89865fa189576978e3a19a5934d34d
  | 60 => 0xa6899b6cd70a8a78a7a66926a289195cf51fa4d8a334d346
  | 61 => 0xa57a1889ea1974d7474d04d0a27a28797696962a289d3693
  | 62 => 0xa0d98d80d8607268d98e479da22a15512508a63a2948d495
  | 63 => 0xa400009a371c79961a7db6dba4fa5a49930ca62a655df5db
  | _ => 0

/-- Without eight adjacent white cells, the limiting black density is at least `13/28`. `ether7Row`
attains it. -/
theorem bulk_lower_no_eight_whites (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 9) N 8) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 51 * K + 41 * N :=
  patch_bound 9 13 28 51 41 (noZeroRun 10 8) (entry rowTable8)
    (fun r s => entry edgeTable8 (edgeIndex 9 r s))
    (by decide +kernel) x p S K N (noZeroRun_of_noWhiteRunOn 9 8 hno)

/-! ### Patterns that attain the bounds -/

/-- Any `T` consecutive terms of a sequence of period `T` have the same sum. -/
theorem sumBelow_cycle (f : Nat → Nat) (T S : Nat) :
    sumBelow (fun n => f ((S + n) % T)) T = sumBelow f T := by
  have front (g : Nat → Nat) (n : Nat) :
      sumBelow g (n + 1) = g 0 + sumBelow (fun i => g (i + 1)) n := by
    induction n with
    | zero => simp [sumBelow]
    | succ n ih => rw [sumBelow, ih, sumBelow]; omega
  induction S with
  | zero => exact sumBelow_congr _ fun j hj => by rw [Nat.zero_add, Nat.mod_eq_of_lt hj]
  | succ S ih =>
    have h := front (fun n => f ((S + n) % T)) T
    rw [sumBelow, ih, Nat.add_mod_right, Nat.add_zero] at h
    have : sumBelow (fun n => f ((S + 1 + n) % T)) T = sumBelow (fun i => f ((S + (i + 1)) % T)) T :=
      sumBelow_congr _ fun j _ => by rw [show S + 1 + j = S + (j + 1) by omega]
    omega

/-- The site of `p + k` on a ring of `W` cells. -/
theorem site_add (p : Int) (k W : Nat) (hW : 0 < W) :
    ((p + k) % W).toNat = ((p % W).toNat + k) % W := by
  have h0 := Int.emod_nonneg p (show (W : Int) ≠ 0 by omega)
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.natCast_emod, Int.natCast_add,
    Int.toNat_of_nonneg h0, Int.emod_add_emod]

/-- A pattern of spatial period `W` that repeats every `T` ticks after moving `d` cells to the west.
Row `s < T` is `cell s`. -/
def wave (cell : Nat → Nat → Bool) (W T d t : Nat) (p : Int) : Bool :=
  cell (t % T) ((p + (d * (t / T) : Nat)) % W).toNat

section
variable {cell : Nat → Nat → Bool} {W T d : Nat} {x : Int → Bool}

theorem wave_shift (hW : 0 < W) (t : Nat) (p : Int) (k : Nat) :
    wave cell W T d t (p + k) = cell (t % T) ((((p + (d * (t / T) : Nat)) % W).toNat + k) % W) := by
  rw [wave, show p + (k : Int) + (d * (t / T) : Nat) = p + (d * (t / T) : Nat) + k by omega,
    site_add _ _ _ hW]

theorem wave_evol (hW : 0 < W) (hT : 0 < T) (start : ∀ p, x p = wave cell W T d 0 p)
    (step : ∀ s : Fin T, ∀ i : Fin W, rule (cell s.val ((i.val + (W - 1)) % W)) (cell s.val i.val)
      (cell s.val ((i.val + 1) % W)) =
        if s.val + 1 = T then cell 0 ((i.val + d) % W) else cell (s.val + 1) i.val)
    (t : Nat) (p : Int) : evol x t p = wave cell W T d t p := by
  induction t generalizing p with
  | zero => exact start p
  | succ t ih =>
    change rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = _
    rw [ih, ih, ih]
    let q : Int := p + (d * (t / T) : Nat)
    have h0 := Int.emod_nonneg q (show (W : Int) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos q (show (0 : Int) < W by omega)
    have west : wave cell W T d t (p - 1) = cell (t % T) (((q % W).toNat + (W - 1)) % W) := by
      rw [wave, ← site_add _ _ _ hW,
        show q + ((W - 1 : Nat) : Int) = p - 1 + (d * (t / T) : Nat) + W by omega, Int.add_emod_right]
    have east := wave_shift (cell := cell) (T := T) (d := d) hW t p 1
    have h := step ⟨t % T, Nat.mod_lt t hT⟩ ⟨(q % W).toNat, by omega⟩
    have cut := Nat.div_add_mod t T
    dsimp only at h
    rw [west, show p + 1 = p + (1 : Nat) from rfl, east]
    refine Eq.trans h ?_
    by_cases last : t % T + 1 = T
    · have e : t + 1 = T * (t / T + 1) := by rw [Nat.mul_add]; omega
      rw [ite_eq_left last, wave, e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hT,
        ← site_add _ _ _ hW, Nat.mul_add, Nat.mul_one]
      congr 3; omega
    · have e : t + 1 = T * (t / T) + (t % T + 1) := by omega
      have lt : t % T + 1 < T := by have := Nat.mod_lt t hT; omega
      rw [ite_eq_right last, wave, e, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.mul_add_div hT,
        Nat.div_eq_of_lt lt]
      rfl

theorem wave_no_white_run (hW : 0 < W) (hT : 0 < T)
    (evolves : ∀ t p, evol x t p = wave cell W T d t p) (L : Nat)
    (black : ∀ s : Fin T, ∀ i : Fin W, ∃ j : Fin L, cell s.val ((i.val + j.val) % W) = true) :
    NoWhiteRun x L := by
  intro t i
  let q : Int := i + (d * (t / T) : Nat)
  have h0 := Int.emod_nonneg q (show (W : Int) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos q (show (0 : Int) < W by omega)
  obtain ⟨j, hj⟩ := black ⟨t % T, Nat.mod_lt t hT⟩ ⟨(q % W).toNat, by omega⟩
  exact ⟨j.val, j.isLt, by rw [evolves, wave_shift hW]; exact hj⟩

/-- In whole multiples of its two periods the pattern has the density of one `W × T` block. -/
theorem wave_pooled (hW : 0 < W) (evolves : ∀ t p, evol x t p = wave cell W T d t p)
    (c : Nat) (block : sumBelow (fun s => score (cell s) W) T = c) (p : Int) (S a b : Nat) :
    pooled x p S (W * a) (T * b) = c * a * b := by
  have row (t : Nat) (q : Int) :
      score (fun j => evol x t (q + j)) (W * a) = score (cell (t % T)) W * a := by
    induction a generalizing q with
    | zero => simp [score]
    | succ a ih =>
      have one : score (fun j => evol x t (q + j)) W = score (cell (t % T)) W := by
        rw [score_eq_sumBelow, score_eq_sumBelow,
          ← sumBelow_cycle (fun i => (cell (t % T) i).toNat) W ((q + (d * (t / T) : Nat)) % W).toNat]
        exact sumBelow_congr _ fun j _ => by rw [evolves, wave_shift hW]
      have rest : score (fun j => evol x t (q + ↑(W + j))) (W * a) =
          score (fun j => evol x t (q + W + j)) (W * a) :=
        score_congr _ _ _ fun j _ => by rw [show q + ↑(W + j) = q + W + ↑j by omega]
      rw [Nat.mul_succ, Nat.add_comm, score_append, one, rest, ih, Nat.mul_succ, Nat.add_comm]
  have rows (n : Nat) :
      pooled x p S (W * a) n = sumBelow (fun u => score (cell ((S + u) % T)) W * a) n := by
    rw [pooled_eq_sumBelow]; exact sumBelow_congr _ fun u _ => row _ _
  rw [rows, sumBelow_mul_right, Nat.mul_right_comm]
  congr 1
  induction b with
  | zero => simp [sumBelow]
  | succ b ih =>
    rw [Nat.mul_succ, sumBelow_append, ih]
    have := sumBelow_cycle (fun s => score (cell s) W) T (S + T * b)
    rw [block] at this
    simp only [Nat.add_assoc] at this ⊢
    rw [this, Nat.mul_succ]

end

private theorem altZ_evol (t : Nat) (p : Int) :
    evol altZ t p = wave (fun _ i => i == 1) 2 1 0 t p := by
  refine wave_evol (by decide) (by decide) (fun q => ?_) (by decide +kernel) t p
  rw [Bool.eq_iff_iff]; simp only [altZ, wave, beq_iff_eq]; omega

/-- `altZ` has no two adjacent white cells. -/
theorem altZ_no_two_whites : NoWhiteRun altZ 2 :=
  wave_no_white_run (by decide) (by decide) altZ_evol 2 (by decide +kernel)

/-- Half the cells of every `2a × N` rectangle of `altZ` are black. -/
theorem altZ_attains (p : Int) (S a N : Nat) : pooled altZ p S (2 * a) N = a * N := by
  simpa using wave_pooled (by decide) altZ_evol 1 (by decide +kernel) p S a N

/-- The row of period 25 that repeats `1100000100101000111110110`. It moves ten cells west a
tick. -/
def wave25Row (p : Int) : Bool := (0b0110111110001010010000011 : Nat).testBit (p % 25).toNat

private theorem wave25_evol (t : Nat) (p : Int) :
    evol wave25Row t p = wave (fun _ => Nat.testBit 0b0110111110001010010000011) 25 1 10 t p :=
  wave_evol (by decide) (by decide) (fun q => by simp [wave, wave25Row]) (by decide +kernel) t p

/-- `wave25Row` never has six adjacent white cells. -/
theorem wave25_no_six_whites : NoWhiteRun wave25Row 6 :=
  wave_no_white_run (by decide) (by decide) wave25_evol 6 (by decide +kernel)

/-- Every `25a × N` rectangle of `wave25Row` has density exactly `12/25`. -/
theorem wave25_attains (p : Int) (S a N : Nat) : pooled wave25Row p S (25 * a) N = 12 * a * N := by
  simpa using wave_pooled (by decide) wave25_evol 12 (by decide +kernel) p S a N

/-- A row of the ether of `Rule30Ether`, with period 7 in space and 4 in time. -/
def ether7Row (p : Int) : Bool := Rule30Ether.ether (p % 7).toNat 0

private theorem ether7_evol (t : Nat) (p : Int) :
    evol ether7Row t p = wave (fun s i => Rule30Ether.ether i s) 7 4 0 t p :=
  wave_evol (by decide) (by decide) (fun q => by simp [wave, ether7Row]) (by decide +kernel) t p

/-- `ether7Row` never has seven adjacent white cells, so it never has eight. -/
theorem ether7_no_seven_whites : NoWhiteRun ether7Row 7 :=
  wave_no_white_run (by decide) (by decide) ether7_evol 7 (by decide +kernel)

/-- Every `7a × 4b` rectangle of `ether7Row` has density exactly `13/28`. -/
theorem ether7_attains (p : Int) (S a b : Nat) : pooled ether7Row p S (7 * a) (4 * b) = 13 * a * b :=
  wave_pooled (by decide) ether7_evol 13 (by decide +kernel) p S a b

/-- The row of period 23 that repeats `10001010110010000000000`. -/
def ring23Row (p : Int) : Bool := (0x001351 : Nat).testBit (p % 23).toNat

private def ring23Rows : Array Nat := #[0x001351, 0x403d5b, 0x604548, 0x30ed7d, 0x192505, 0x6ffd8d]

private theorem ring23_evol (t : Nat) (p : Int) :
    evol ring23Row t p = wave (fun s => (ring23Rows[s]!).testBit) 23 6 2 t p :=
  wave_evol (by decide) (by decide) (fun q => by simp [wave, ring23Row, ring23Rows])
    (by decide +kernel) t p

/-- The evolution of `ring23Row` has period 138. -/
theorem ring23_period (t : Nat) (p : Int) : evol ring23Row (t + 138) p = evol ring23Row t p := by
  rw [ring23_evol, ring23_evol, wave, wave, show (t + 138) % 6 = t % 6 by omega]
  congr 1; omega

/-- `ring23Row` never has eleven adjacent white cells. -/
theorem ring23_no_eleven_whites : NoWhiteRun ring23Row 11 :=
  wave_no_white_run (by decide) (by decide) ring23_evol 11 (by decide +kernel)

/-- Every `23a × 6b` rectangle of `ring23Row` has density exactly `63/138 = 21/46`. This is below
`13/28`, so `13/28` is not a bound for all periodic evolutions. -/
theorem ring23_attains (p : Int) (S a b : Nat) : pooled ring23Row p S (23 * a) (6 * b) = 63 * a * b :=
  wave_pooled (by decide) ring23_evol 63 (by decide +kernel) p S a b

/-! ### West of two adjacent columns of a common period -/

open Rule30PairedColumnRuns (PerAll per_mod zero_run_le)

theorem paired_columns_no_white_run (x : Int → Bool) (P : Nat) (hP : 2 ≤ P) (c : Int)
    (h0 : PerAll x c P) (h1 : PerAll x (c + 1) P) (hnz : ∃ t, evol x t c = true)
    (t : Nat) (i : Int) (hi : i + (2 * P - 1 : Int) ≤ c) :
    ∃ j : Nat, j < 2 * P - 1 ∧ evol x t (i + j) = true := by
  refine Classical.byContradiction fun no => ?_
  let y : Int → Bool := fun q => evol x t (q + c)
  have moved (s : Nat) (q : Int) : evol y s q = evol x (t + s) (q + c) :=
    (evol_shift_all (x := y) (d := c) (fun _ => rfl) s q).symm.trans (evol_restart x t s (q + c))
  have hy0 : PerAll y 0 P := fun s => by
    rw [moved, moved, Int.zero_add, ← Nat.add_assoc]; exact h0 (t + s)
  have hy1 : PerAll y 1 P := fun s => by
    rw [moved, moved, Int.add_comm 1 c, ← Nat.add_assoc]; exact h1 (t + s)
  obtain ⟨u, hu⟩ := hnz
  have late : t ≤ u + t * P := Nat.le_trans (Nat.le_mul_of_pos_right t (by omega)) (Nat.le_add_left _ _)
  have hle := zero_run_le y P hP hy0 hy1
    ⟨u + t * P - t, by
      rw [moved, Int.zero_add, show t + (u + t * P - t) = u + t * P by omega, per_mod x c P h0, hu]⟩
    (c - i - (2 * P - 2 : Nat)).toNat (2 * P - 1) (by omega) (fun k k1 k2 => by
      refine Bool.eq_false_iff.mpr fun black => no ⟨(-(k : Int) + c - i).toNat, by omega, ?_⟩
      rw [show i + ↑((-(k : Int) + c - i).toNat) = -(k : Int) + c by omega]; exact black)
  omega

/-- West of two adjacent columns of period `P ≥ 3`, the first not always white, the limiting black
density is at least `3 / (P + 3)`. -/
theorem paired_columns_bulk_lower (x : Int → Bool) (P : Nat) (hP : 3 ≤ P) (c : Int)
    (h0 : PerAll x c P) (h1 : PerAll x (c + 1) P) (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) + (2 * P : Int) - 1 ≤ c) :
    3 * ((K * N : Nat) : Int) ≤
      ((P : Int) + 3) * (pooled x p S K N : Int) +
      (3 * ((P : Int) - 1) * ((P : Int) - 1) + (P : Int)) * (K : Int) +
      (6 * ((P : Int) - 1) * ((P : Int) - 1) * ((P : Int) - 1) +
        28 * ((P : Int) - 1) * ((P : Int) - 1) + (P : Int)) * (N : Int) := by
  have h := bulk_lower_no_white_run x (P - 1) (by omega) p S K N (fun t i _ _ _ hi2 => by
    have hres := paired_columns_no_white_run x P (by omega) c h0 h1 hnz t i (by omega)
    simpa [show 2 * (P - 1) + 1 = 2 * P - 1 by omega] using hres)
  have hPcast : ((P - 1 : Nat) : Int) = (P : Int) - 1 := by omega
  rw [hPcast] at h
  grind

/-- West of two adjacent columns of a common period 1, 2 or 3, the first not always white, the
limiting black density is at least `1/2`. -/
theorem paired_columns_period_le_three (x : Int → Bool) (P : Nat) (hP1 : 1 ≤ P) (hP3 : P ≤ 3) (c : Int)
    (h0 : PerAll x c P) (h1 : PerAll x (c + 1) P) (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) + 5 ≤ c) :
    ((K * N : Nat) : Int) ≤ 2 * (pooled x p S K N : Int) + 5 * (K : Int) + 55 * (N : Int) := by
  have h := bulk_lower_no_white_run x 2 (by decide) p S K N (fun t i _ _ _ hi2 => by
    by_cases hP2 : 2 ≤ P
    · obtain ⟨j, hj, hT⟩ := paired_columns_no_white_run x P hP2 c h0 h1 hnz t i (by omega)
      exact ⟨j, by omega, hT⟩
    · obtain rfl : P = 1 := by omega
      obtain ⟨j, hj, hT⟩ := paired_columns_no_white_run x 2 (by decide) c
        (fun s => (per_mod x c 1 h0 2 s).symm) (fun s => (per_mod x (c + 1) 1 h1 2 s).symm)
        hnz t i (by omega)
      exact ⟨j, by omega, hT⟩)
  omega

/-- West of two adjacent columns of period 4, the first not always white, the limiting black density
is at least `13/28`. -/
theorem paired_columns_period_four (x : Int → Bool) (c : Int)
    (h0 : PerAll x c 4) (h1 : PerAll x (c + 1) 4) (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) + 9 ≤ c) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 51 * K + 41 * N := by
  apply bulk_lower_no_eight_whites x p S K N
  intro t i _ _ _ hi2
  obtain ⟨j, hj, hT⟩ := paired_columns_no_white_run x 4 (by decide) c h0 h1 hnz t i (by omega)
  exact ⟨j, by omega, hT⟩

/-! ### Inside a settled western strip -/

/-- The last black cell before a white cell `a`, given a black cell `d` places before it. -/
private theorem last_black (f : Int → Bool) (a : Int) (d : Nat)
    (h : f (a - d) = true) (ha : f a = false) :
    ∃ g : Int, a - d ≤ g ∧ g < a ∧ f g = true ∧ ∀ k, g < k → k ≤ a → f k = false := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases later : ∃ e < d, f (a - e) = true
    · obtain ⟨e, he, black⟩ := later
      obtain ⟨g, h1, h2, h3, h4⟩ := ih e he black
      exact ⟨g, by omega, h2, h3, h4⟩
    · refine ⟨a - d, by omega, ?_, h, fun k h1 h2 => ?_⟩
      · rcases d with _ | d
        · simp_all
        · omega
      · refine Bool.eq_false_iff.mpr fun black => later ⟨(a - k).toNat, by omega, ?_⟩
        rwa [show a - ((a - k).toNat : Int) = k by omega]

private theorem settled_strip_no_white_run (c : Int → Bool)
    (edge : c 0 = true) (west : ∀ j < 0, c j = false)
    (P K t : Nat) (hP : 1 ≤ P) (htP : P ≤ t)
    (hper : ∀ j : Nat, j < K →
      evol c t ((j : Int) - t) = evol c (t - P) ((j : Int) - (t - P : Nat)))
    (a : Int) (haL : -(t : Int) ≤ a) (haR : a + (2 * P : Int) + t ≤ K) :
    ∃ j : Nat, j < 2 * P ∧ evol c t (a + j) = true := by
  refine Classical.byContradiction fun no => ?_
  have white : ∀ j : Nat, j < 2 * P → evol c t (a + j) = false := fun j hj => by
    cases h : evol c t (a + j) with
    | false => rfl
    | true => exact absurd ⟨j, hj, h⟩ no
  have left (s : Nat) : evol c s (-(s : Int)) = true := by
    simpa using Rule30FiniteConfigs.evol_left_edge (lo := 0) edge west s
  have out (s : Nat) (q : Int) (h : q < -(s : Int)) : evol c s q = false :=
    Rule30FiniteConfigs.evol_eq_false_of_lt (lo := 0) west s q (by omega)
  obtain ⟨g, g1, g2, g3, g4⟩ := last_black (evol c t) a (a + t).toNat
    (by rw [show a - ((a + t).toNat : Int) = -t by omega]; exact left t)
    (by simpa using white 0 (by omega))
  have := Rule30SettledRepeats.lemma_B3_sharp c 0 t P (g + t) (a + 2 * P - 1 + t)
    (a + 2 * P - 1 + t) hP htP (by omega) (Int.le_refl _) (fun k hk => by
      unfold Rule30ClockNearSquares.D
      by_cases kn : k < 0
      · rw [out _ _ (by omega), out _ _ (by omega)]
      · have := hper k.toNat (by omega)
        rw [show (k.toNat : Int) = k by omega] at this
        rw [show (0 : Int) - (t : Int) + k = k - t by omega, this]
        congr 1; omega)
    (by unfold Rule30ClockNearSquares.D; rw [show (0 : Int) - t + (g + t) = g by omega]; exact g3)
    (fun k h1 h2 => by
      unfold Rule30ClockNearSquares.D
      by_cases q : (0 : Int) - t + k ≤ a
      · exact g4 _ (by omega) q
      · have := white (0 - t + k - a).toNat (by omega)
        rwa [show a + ((0 - (t : Int) + k - a).toNat : Int) = 0 - t + k by omega] at this)
  omega

/-- The bound of `bulk_lower_no_white_run` with `r = P` for a rectangle inside a settled western
strip of period `P ≥ 2`, for any row with a leftmost black cell. Each row need only agree with the
row `P` ticks earlier. The rectangle must fit in the strip, so for small `P` the boundary terms
exceed its area. -/
theorem settled_strip_bulk_lower (c : Int → Bool)
    (edge : c 0 = true) (west : ∀ j < 0, c j = false)
    (P K : Nat) (hP : 2 ≤ P) (p : Int) (S K' N' : Nat) (hSP : P ≤ S)
    (hper : ∀ t : Nat, S ≤ t → t ≤ S + N' → ∀ j : Nat, j < K →
      evol c t ((j : Int) - t) = evol c (t - P) ((j : Int) - (t - P : Nat)))
    (hL : -(S : Int) ≤ p - (2 * P : Int) - 1)
    (hR : p + (K' : Int) + (2 * P : Int) + 1 + ((S + N' : Nat) : Int) ≤ (K : Int)) :
    3 * ((K' * N' : Nat) : Int) ≤
      ((P : Int) + 4) * (pooled c p S K' N' : Int) +
      (3 * (P : Int) * (P : Int) + (P : Int) + 1) * (K' : Int) +
      (6 * (P : Int) * (P : Int) * (P : Int) +
        28 * (P : Int) * (P : Int) + (P : Int) + 1) * (N' : Int) := by
  apply bulk_lower_no_white_run c P hP p S K' N'
  intro t i ht1 ht2 hi1 hi2
  obtain ⟨j, hj, hT⟩ := settled_strip_no_white_run c edge west P K t (by omega) (by omega)
    (hper t ht1 ht2) i (by omega) (by omega)
  exact ⟨j, by omega, hT⟩

end Ruliology.CellularAutomata.Rule30BulkLowerDensity
