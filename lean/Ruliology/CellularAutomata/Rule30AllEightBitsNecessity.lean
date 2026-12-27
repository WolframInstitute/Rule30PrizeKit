module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30Certificates.AllEightBitsSeam
public import Ruliology.CellularAutomata.Rule30Certificates.AllEightBits111
public import Ruliology.CellularAutomata.Rule30Certificates.AllEightBits101

/-!
# Rule 30: necessity of all eight local transition rules for super-Rule-90 cone mass

For every omitted transition `b < 8` we exhibit a single-seed diagram with small cone mass.
At each occurrence of `b` inside the cone, the output is free to vary independently.

For each local neighborhood `b ∈ {0..7}` encoded by `tripleOf l c r = 4 * l + 2 * c + r`, a
spacetime diagram `X : Nat → Int → Bool` satisfies `IsM7 b X` if it starts from the single black
cell `Rule30Jen.cell 0`, vanishes outside the light cone `|x| ≤ t`, and obeys `Rule30Jen.rule` at
every site `|x| ≤ t + 1` whose parent triple is not `b`. Rule 30 itself (`Rule30Jen.cell`)
satisfies `IsM7 b` for every `b` (`rule30_cell_isM7`). For `b ≠ 0`, `InLightCone X` is consistent
with applying all seven remaining transitions across all of `Int` since `000` maps to `false`.

## Main results

* `rule30_M7_det_and_mod94_closed_forms`: exact closed-form cone black counts for the three
  deterministic relaxations and the modified Rule 94 two-block relaxation:
  - `b = 4` (`100`, Rule 14): `coneBlacks X T = 2 * T - 1` for all `T ≥ 1`;
  - `b = 2` (`010`, Rule 26): `coneBlacks X (2 ^ k) = 3 ^ k` for all `k`;
  - `b = 3` (`011`, Rule 22): `coneBlacks X (2 ^ k) = 4 * 3 ^ (k - 1)` for all `k ≥ 1`;
  - `b = 6` (`110`, modified Rule 94): `coneBlacks X (2 ^ k) = 2 * 3 ^ k - 2 ^ k` for all `k`.
* `rule30_M7_000_and_001_closed_forms`: exact closed-form cone black counts for the two recursive
  relaxations:
  - `b = 0` (`000`): `coneBlacks X (2 ^ m) = 20 * 3 ^ (m - 2) - 2 ^ (m + 1) + 1` for all `m ≥ 2`;
  - `b = 1` (`001`): `coneBlacks X (2 ^ (k + 1)) = 4 * 3 ^ k` for all `k ≥ 1`.
* `rule30_M7_101_and_111_closed_forms`: exact closed-form cone black counts for the two five-zone
  periodic seam relaxations (`Rule30Certificates.AllEightBits101` and
  `Rule30Certificates.AllEightBits111`):
  - `b = 5` (`101`): `2 * coneBlacks X (36 * 2 ^ k - 12) = 2931 * 3 ^ k - 2496 * 2 ^ k + 333` for all `k`;
  - `b = 7` (`111`): `coneBlacks X (24 * 2 ^ k - 12) = 848 * 3 ^ k + 211 - 960 * 2 ^ k` for all `k`.
* `rule30_all_eight_bits_necessity`: unified all-bits necessity theorem. For every `b < 8`, there
  exists `X` with `IsM7 b X` such that `coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k` for every `k` and
  `coneBlacks X T ≤ 1466 * 3 ^ (Nat.log2 T + 1)` for every `T`.

## Relation to other catalog modules

`Rule30ConePacking.singleton_cone` proves `5 * 3 ^ k + 18 * 2 ^ k + 45 ≤ 126 * blacks (2 ^ k) cell`
for `k ≥ 3` using only the three transitions `Rule30Jen.rule false false false = false`,
`Rule30Jen.rule false false true = true`, and `Rule30Jen.rule true false false = true`, and
the occupied-site square bound `Rule30LocalBlackMass.rule30_singleton_black_mass`
for `0 < N ≤ t` and `cell t x = true` gives `3 ^ (Nat.log2 N) ≤ 3 ^ 8 * blackbox cell t x N`.
Here `coneBlacks X T` sums rows `0 .. T - 1` (matching `Rule30ConePacking.blacks (T - 1) X` for `T ≥ 1`).
For each `b < 8`, one witness satisfies `coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k` at every scale.
Thus the seed, the light cone and any seven transition constraints alone cannot imply a
uniform lower bound growing faster than `3 ^ k` at time `2 ^ k`. The omitted transition need
not have a fixed replacement value, so this conclusion concerns the unrestricted relaxation.
Rule 30 Prize Problem 2 remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AllEightBitsNecessity

open Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary renaming total → sumNat
open Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary (total_add)

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Certificates.AllEightBitsSeam
open Ruliology.CellularAutomata.Rule30Certificates.AllEightBits111
open Ruliology.CellularAutomata.Rule30Certificates.AllEightBits101

/-- Single-seed initial condition matching `Rule30Jen.cell 0`. -/
def IsSingleSeed (X : Nat → Int → Bool) : Prop :=
  ∀ x : Int, X 0 x = Rule30Jen.cell 0 x

/-- Vanishing outside the light cone `|x| ≤ t`. -/
def InLightCone (X : Nat → Int → Bool) : Prop :=
  ∀ (t : Nat) (x : Int), (x < -(t : Int) ∨ (t : Int) < x) → X t x = false

/-- Unrestricted seven-rule relaxation of Rule 30 omitting local triple `b < 8`. -/
def IsM7 (b : Nat) (X : Nat → Int → Bool) : Prop :=
  IsSingleSeed X ∧ InLightCone X ∧
  ∀ (t : Nat) (x : Int), -(t + 1 : Int) ≤ x → x ≤ (t + 1 : Int) →
    tripleOf (X t (x - 1)) (X t x) (X t (x + 1)) ≠ b →
    X (t + 1) x = Rule30Jen.rule (X t (x - 1)) (X t x) (X t (x + 1))

/-- Number of black cells in row `t` inside the light cone `[-t, t]`. -/
def rowBlacks (X : Nat → Int → Bool) (t : Nat) : Nat :=
  ((List.range (2 * t + 1)).filter (fun j : Nat => X t ((j : Int) - (t : Int)))).length

/-- Total number of black cells in the first `T` rows `0 .. T - 1` inside the light cone. -/
def coneBlacks (X : Nat → Int → Bool) (T : Nat) : Nat :=
  ((List.range T).map (rowBlacks X)).sum

/-- Genuine single-seed Rule 30 (`Rule30Jen.cell`) satisfies `IsM7 b` for every `b`. -/
theorem rule30_cell_isM7 (b : Nat) : IsM7 b Rule30Jen.cell := by
  refine ⟨fun _ => rfl, ?_, fun _ _ _ _ _ => rfl⟩
  intro t x hx
  rcases hx with hlt | hgt
  · exact Rule30Jen.cell_eq_false_of_lt t x hlt
  · exact Rule30Diagonals.cell_eq_false_of_gt t x hgt

/-! ### Bridge between `List`-based counts and `sumNat` / `rowToCone` -/

private theorem length_filter_range_eq_sumNat (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter p).length = sumNat n (fun j => (p j).toNat) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, sumNat]
    cases hp : p k <;> simp [hp]

private theorem sum_map_range_eq_sumNat (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = sumNat n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, sumNat]
    simp

private theorem coneBlacks_mono (X : Nat → Int → Bool) {a b : Nat} (h : a ≤ b) :
    coneBlacks X a ≤ coneBlacks X b := by
  unfold coneBlacks
  rw [sum_map_range_eq_sumNat, sum_map_range_eq_sumNat]
  exact sumNat_mono_len a b h (rowBlacks X)

private def rowToCone (row : Nat → Nat → Bool) (t : Nat) (x : Int) : Bool :=
  if -(t : Int) ≤ x ∧ x ≤ (t : Int) then row t (x + (t : Int)).toNat else false

private theorem rowToCone_isM7 (b : Nat) (row : Nat → Nat → Bool)
    (h0 : row 0 0 = true)
    (hstep : ∀ t, ValidStep b (2 * t + 1) (row t) (row (t + 1))) :
    IsM7 b (rowToCone row) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold rowToCone Rule30Jen.cell
    by_cases hx : x = 0
    · subst hx; simp [h0]
    · have hnot : ¬ ((0 : Int) ≤ x ∧ x ≤ (0 : Int)) := by omega
      simp [hx, hnot]
  · intro t x hx
    unfold rowToCone
    have hnot : ¬ (-(t : Int) ≤ x ∧ x ≤ (t : Int)) := by omega
    simp only [hnot, ↓reduceIte]
  · intro t x hlo hhi hne
    let j : Nat := (x + ((t + 1 : Nat) : Int)).toNat
    have hj_lt : j < 2 * t + 3 := by omega
    have hl : rowToCone row t (x - 1) = (if 2 ≤ j then rowAt (2 * t + 1) (row t) (j - 2) else false) := by
      unfold rowToCone rowAt
      by_cases h2 : 2 ≤ j
      · by_cases hlt : j - 2 < 2 * t + 1
        · have hin : -(t : Int) ≤ x - 1 ∧ x - 1 ≤ (t : Int) := by omega
          simp only [hin, and_self, ↓reduceIte, h2, hlt]
          congr 1; omega
        · have hout : ¬ (-(t : Int) ≤ x - 1 ∧ x - 1 ≤ (t : Int)) := by omega
          simp only [hout, ↓reduceIte, h2, hlt]
      · have hout : ¬ (-(t : Int) ≤ x - 1 ∧ x - 1 ≤ (t : Int)) := by omega
        simp only [hout, ↓reduceIte, h2]
    have hc : rowToCone row t x = (if 1 ≤ j then rowAt (2 * t + 1) (row t) (j - 1) else false) := by
      unfold rowToCone rowAt
      by_cases h1 : 1 ≤ j
      · by_cases hlt : j - 1 < 2 * t + 1
        · have hin : -(t : Int) ≤ x ∧ x ≤ (t : Int) := by omega
          simp only [hin, and_self, ↓reduceIte, h1, hlt]
          congr 1; omega
        · have hout : ¬ (-(t : Int) ≤ x ∧ x ≤ (t : Int)) := by omega
          simp only [hout, ↓reduceIte, h1, hlt]
      · have hout : ¬ (-(t : Int) ≤ x ∧ x ≤ (t : Int)) := by omega
        simp only [hout, ↓reduceIte, h1]
    have hr : rowToCone row t (x + 1) = rowAt (2 * t + 1) (row t) j := by
      unfold rowToCone rowAt
      by_cases hlt : j < 2 * t + 1
      · have hin : -(t : Int) ≤ x + 1 ∧ x + 1 ≤ (t : Int) := by omega
        simp only [hin, and_self, ↓reduceIte, hlt]
        congr 1; omega
      · have hout : ¬ (-(t : Int) ≤ x + 1 ∧ x + 1 ≤ (t : Int)) := by omega
        simp only [hout, ↓reduceIte, hlt]
    have htr : tripleOf (rowToCone row t (x - 1)) (rowToCone row t x) (rowToCone row t (x + 1)) =
               tripleAt (2 * t + 1) (row t) j := by
      rw [hl, hc, hr]; rfl
    rw [← r30Bit_tripleOf]
    rw [htr] at hne ⊢
    have hnxt : rowToCone row (t + 1) x = row (t + 1) j := by
      unfold rowToCone
      have hin : -((t + 1 : Nat) : Int) ≤ x ∧ x ≤ ((t + 1 : Nat) : Int) := by omega
      simp only [hin, and_self, ↓reduceIte]; rfl
    rw [hnxt]
    exact hstep t j hj_lt hne

private theorem rowBlacks_rowToCone (row : Nat → Nat → Bool) (t : Nat) :
    rowBlacks (rowToCone row) t = rowWeight (2 * t + 1) (row t) := by
  unfold rowBlacks rowWeight
  rw [length_filter_range_eq_sumNat]
  apply sumNat_congr
  intro j hj
  unfold rowToCone
  have hin : -(t : Int) ≤ (j : Int) - (t : Int) ∧ (j : Int) - (t : Int) ≤ (t : Int) := by omega
  simp only [hin, and_self, ↓reduceIte]
  congr 2; omega

private theorem coneBlacks_rowToCone (row : Nat → Nat → Bool) (T : Nat) :
    coneBlacks (rowToCone row) T = sumNat T (fun t => rowWeight (2 * t + 1) (row t)) := by
  unfold coneBlacks
  rw [sum_map_range_eq_sumNat]
  apply sumNat_congr; intro t _; exact rowBlacks_rowToCone row t

/-! ### Deterministic and modified Rule 94 witnesses (`b = 4, 2, 3, 6`) -/

private def row100 : Nat → Nat → Bool
  | 0, j => j == 0
  | _ + 1, j => (j == 0) || (j == 1)

private theorem m7_100_exact : ∃ X, IsM7 4 X ∧ ∀ T ≥ 1, coneBlacks X T = 2 * T - 1 := by
  refine ⟨rowToCone row100, rowToCone_isM7 4 row100 rfl ?_, ?_⟩
  · intro t j hj hne
    cases t with
    | zero =>
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [row100, tripleAt, rowAt, tripleOf, r30Bit] at hne ⊢
    | succ k =>
      by_cases h0 : j = 0
      · subst h0; simp [row100, tripleAt, rowAt, tripleOf, r30Bit]
      · by_cases h1 : j = 1
        · subst h1; simp [row100, tripleAt, rowAt, tripleOf, r30Bit]
        · by_cases h2 : j = 2
          · subst h2; simp [row100, tripleAt, rowAt, tripleOf, r30Bit]
          · by_cases h3 : j = 3
            · subst h3; simp [row100, tripleAt, rowAt, tripleOf] at hne
            · have htr : tripleAt (2 * (k + 1) + 1) (row100 (k + 1)) j = 0 := by
                unfold tripleAt rowAt row100
                simp only [show 2 ≤ j by omega, show 1 ≤ j by omega, ↓reduceIte]
                have e2 : (if j - 2 < 2 * (k + 1) + 1 then (j - 2 == 0) || (j - 2 == 1) else false) = false := by
                  split <;> simp [show j - 2 ≠ 0 by omega, show j - 2 ≠ 1 by omega]
                have e1 : (if j - 1 < 2 * (k + 1) + 1 then (j - 1 == 0) || (j - 1 == 1) else false) = false := by
                  split <;> simp [show j - 1 ≠ 0 by omega, show j - 1 ≠ 1 by omega]
                have e0 : (if j < 2 * (k + 1) + 1 then (j == 0) || (j == 1) else false) = false := by
                  split <;> simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
                rw [e2, e1, e0]; rfl
              rw [htr]; simp [row100, show j ≠ 0 by omega, show j ≠ 1 by omega, r30Bit]
  · intro T hT
    rw [coneBlacks_rowToCone]
    induction T with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => decide
      | succ r =>
        rw [sumNat, ih (by omega)]
        have hw : rowWeight (2 * (r + 1) + 1) (row100 (r + 1)) = 2 := by
          unfold rowWeight
          rw [show 2 * (r + 1) + 1 = 2 + (2 * r + 1) by omega, sumNat_add]
          have h0 : sumNat 2 (fun j => (row100 (r + 1) j).toNat) = 2 := by simp [sumNat, row100]
          have hrest : sumNat (2 * r + 1) (fun i => (row100 (r + 1) (2 + i)).toNat) = 0 :=
            sumNat_zero _ _ (fun i _ => by simp [row100, show 2 + i ≠ 1 by omega])
          rw [h0, hrest]
        rw [hw]; omega

private theorem iterECA_double (rule N : Nat) (h0 : ecaBit rule 0 = false) (hN : 1 ≤ N)
    (hpow : ∀ j < 2 * N + 1, iterECA rule N j = ((j == 0) || (j == 2 * N))) :
    ∀ s < N, ∀ j < 2 * (N + s) + 1,
      iterECA rule (N + s) j = concatRow (2 * s + 1) (2 * N - 2 * s - 1) (iterECA rule s) (iterECA rule s) j := by
  intro s hs
  induction s with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj ⊢
    rw [hpow j hj]
    unfold concatRow iterECA
    rw [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.add_sub_of_le (Nat.le_trans (by decide : 1 ≤ 2) (Nat.mul_le_mul_left 2 hN))]
    match j with
    | 0 => rfl
    | k + 1 =>
      have n1 : ¬ k + 1 < 1 := Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le k))
      have n0 : (k + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero k)
      by_cases h1 : k + 1 < 2 * N
      · simp only [n1, h1, ↓reduceIte, n0, beq_false_of_ne (Nat.ne_of_lt h1)]; rfl
      · have hje : k + 1 = 2 * N := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt h1)
        rw [hje]
        simp only [Nat.not_lt.mpr (Nat.le_trans (by decide : 1 ≤ 2) (Nat.mul_le_mul_left 2 hN)),
                   Nat.lt_irrefl, Nat.sub_self, ↓reduceIte, beq_self_eq_true, Bool.or_true]
  | succ r ihr =>
    have hprev := ihr (Nat.lt_of_succ_lt hs)
    intro j _
    have hle : 2 * (r + 1) + 1 ≤ 2 * N := by
      have h1 : r + 2 ≤ N := hs
      have h2 := Nat.mul_le_mul_left 2 h1
      rw [Nat.mul_add] at h2
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left (by decide : 2 + 1 ≤ 2 * 2) _) h2
    have hgap : 2 * N - 2 * r - 1 = (2 * N - 2 * (r + 1) - 1) + 2 := by
      rw [Nat.sub_sub, Nat.sub_sub, Nat.mul_add, Nat.mul_one, Nat.add_right_comm (2 * r) 2 1]
      symm; apply Nat.eq_sub_of_add_eq
      have h1 : 2 * r + 1 + 2 ≤ 2 * N := by rwa [Nat.mul_add, Nat.mul_one, Nat.add_right_comm] at hle
      have h2 := Nat.sub_add_cancel h1
      simpa only [Nat.add_assoc, Nat.add_left_comm 2, Nat.add_comm 2] using h2
    have hw : 2 * (N + r) + 1 = (2 * r + 1) + (2 * N - 2 * (r + 1) - 1) + 2 + (2 * r + 1) := by
      rw [Nat.add_assoc (2 * r + 1) _ 2, ← hgap, Nat.sub_sub, Nat.mul_add,
          Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ 2) (by rwa [Nat.mul_add, Nat.mul_one, Nat.add_right_comm] at hle)),
          Nat.add_assoc]
    change stepECA rule (2 * (N + r) + 1) (iterECA rule (N + r)) j = _
    unfold stepECA
    rw [tripleAt_congr (2 * (N + r) + 1) (iterECA rule (N + r))
          (concatRow (2 * r + 1) ((2 * N - 2 * (r + 1) - 1) + 2) (iterECA rule r) (iterECA rule r))
          (fun i hi => by rw [hprev i hi, hgap]) j, hw]
    exact concatRow_stepECA rule (2 * r + 1) (2 * N - 2 * (r + 1) - 1) (2 * r + 1) h0 (iterECA rule r) (iterECA rule r) j

private theorem iterECA_double_sum (rule N : Nat) (h0 : ecaBit rule 0 = false) (hN : 1 ≤ N)
    (hpow : ∀ j < 2 * N + 1, iterECA rule N j = ((j == 0) || (j == 2 * N))) :
    sumNat (2 * N) (fun t => rowWeight (2 * t + 1) (iterECA rule t)) =
      3 * sumNat N (fun t => rowWeight (2 * t + 1) (iterECA rule t)) := by
  have hdup := iterECA_double rule N h0 hN hpow
  rw [show 2 * N = N + N by omega, sumNat_add]
  have hwt : ∀ s < N, rowWeight (2 * (N + s) + 1) (iterECA rule (N + s)) =
      rowWeight (2 * s + 1) (iterECA rule s) + rowWeight (2 * s + 1) (iterECA rule s) := by
    intro s hs
    have hw : 2 * (N + s) + 1 = (2 * s + 1) + (2 * N - 2 * s - 1) + (2 * s + 1) := by omega
    rw [← concatRow_weight (2 * s + 1) (2 * N - 2 * s - 1) (2 * s + 1) (iterECA rule s) (iterECA rule s), ← hw]
    exact sumNat_congr _ _ _ (fun j hj => by rw [hdup s hs j hj])
  rw [sumNat_congr _ _ _ hwt, total_add]; omega

private def row010 : Nat → Nat → Bool := iterECA 26

private theorem m7_010_exact : ∃ X, IsM7 2 X ∧ ∀ k : Nat, coneBlacks X (2 ^ k) = 3 ^ k := by
  have hm7 : IsM7 2 (rowToCone row010) :=
    rowToCone_isM7 2 row010 rfl (fun t => validStep_of_eca 2 26 (2 * t + 1) (row010 t) (by decide))
  have hmain : ∀ k : Nat,
      (∀ j < 2 ^ (k + 1) - 1, row010 (2 ^ k - 1) j = (j % 2 == 0)) ∧
      (∀ j < 2 ^ (k + 1) + 1, row010 (2 ^ k) j = ((j == 0) || (j == 2 ^ (k + 1)))) ∧
      sumNat (2 ^ k) (fun t => rowWeight (2 * t + 1) (row010 t)) = 3 ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun j hj => ?_, fun j hj => ?_, rfl⟩
      · cases j with | zero => rfl | succ _ => exact absurd hj (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le _)))
      · match j, hj with | 0, _ | 1, _ | 2, _ => rfl
    | succ m ih =>
      obtain ⟨hlast, hpow, hsum⟩ := ih
      have h2m : 1 ≤ 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
      have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2m2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
      have h2p : 2 * 2 ^ (m + 1) = 2 ^ (m + 2) := by rw [Nat.pow_succ 2 (m + 1), Nat.mul_comm]
      have hpow'0 : ∀ j < 2 * 2 ^ m + 1, iterECA 26 (2 ^ m) j = ((j == 0) || (j == 2 * 2 ^ m)) := by
        simpa only [row010, h2m1] using hpow
      have hdup := iterECA_double 26 (2 ^ m) rfl h2m hpow'0
      have hsplit_t : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by rw [h2m1, Nat.two_mul, Nat.add_sub_assoc h2m]
      have hlt_t : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt h2m (by decide : 0 < 1)
      have hwL : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
        rw [Nat.mul_sub_left_distrib, ← h2m1, ← Nat.sub_add_comm (h2m1 ▸ Nat.mul_le_mul_left 2 h2m),
            Nat.sub_add_eq (2 ^ (m + 1) + 1) 1 1, Nat.add_sub_cancel]
      have hgap1 : 2 * 2 ^ m - 2 * (2 ^ m - 1) - 1 = 1 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_sub]
        symm; apply Nat.eq_sub_of_add_eq
        rw [Nat.add_comm 1 (2 * 2 ^ m - 2 + 1), Nat.add_assoc, show 1 + 1 = 2 by rfl, Nat.sub_add_cancel (Nat.mul_le_mul_left 2 h2m)]
      have hlast' : ∀ j < 2 ^ (m + 2) - 1, row010 (2 ^ (m + 1) - 1) j = (j % 2 == 0) := by
        intro j hj
        have hj' : j < 2 * (2 ^ m + (2 ^ m - 1)) + 1 := by
          rw [← hsplit_t, Nat.mul_sub_left_distrib, h2p,
              ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 4) (h2m2 ▸ Nat.mul_le_mul_left 4 h2m)),
              Nat.sub_add_eq (2 ^ (m + 2) + 1) 1 1, Nat.add_sub_cancel]; exact hj
        rw [hsplit_t]; change iterECA 26 _ j = _
        rw [hdup (2 ^ m - 1) hlt_t j hj']
        unfold concatRow; rw [hgap1, hwL]
        have hadd1 : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) (h2m1 ▸ Nat.mul_le_mul_left 2 h2m))
        by_cases h1 : j < 2 ^ (m + 1) - 1
        · simp only [h1, ↓reduceIte]; exact hlast j h1
        · by_cases h2 : j < 2 ^ (m + 1) - 1 + 1
          · have hje : j = 2 ^ (m + 1) - 1 := Nat.le_antisymm (Nat.le_of_lt_succ h2) (Nat.le_of_not_lt h1)
            have hodd : j % 2 = 1 := by
              rw [hje]
              have hsum : (2 ^ (m + 1) - 1 + 1) % 2 = 0 := by rw [hadd1, h2m1, Nat.mul_mod_right]
              rw [Nat.add_mod] at hsum; have hlt := Nat.mod_lt (2 ^ (m + 1) - 1) (by decide : 0 < 2)
              generalize (2 ^ (m + 1) - 1) % 2 = r at hsum hlt; match r, hlt, hsum with | 1, _, _ => rfl
            simp only [h1, h2, hodd, ↓reduceIte]; rfl
          · simp only [h1, h2, ↓reduceIte]
            rw [hadd1]
            change row010 (2 ^ m - 1) _ = _
            have hge : 2 ^ (m + 1) ≤ j := Nat.le_of_not_lt (hadd1 ▸ h2)
            have hsub_lt : j - 2 ^ (m + 1) < 2 ^ (m + 1) - 1 := by
              apply Nat.sub_lt_left_of_lt_add hge
              rwa [← Nat.add_sub_assoc (Nat.le_trans (by decide : 1 ≤ 2) (h2m1 ▸ Nat.mul_le_mul_left 2 h2m)), ← Nat.two_mul, h2p]
            have hmod : (j - 2 ^ (m + 1)) % 2 = j % 2 := by
              have : (j - 2 ^ (m + 1) + 2 ^ (m + 1)) % 2 = j % 2 := by rw [Nat.sub_add_cancel hge]
              rw [← this, Nat.add_mod, h2m1, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
            rw [hlast (j - 2 ^ (m + 1)) hsub_lt, hmod]
      have hpow' : ∀ j < 2 ^ (m + 2) + 1, row010 (2 ^ (m + 1)) j = ((j == 0) || (j == 2 ^ (m + 2))) := by
        intro j hj
        have hpos1 : 1 ≤ 2 ^ (m + 1) := Nat.le_trans (by decide : 1 ≤ 2) (h2m1 ▸ Nat.mul_le_mul_left 2 h2m)
        have hw2 : 2 * (2 ^ (m + 1) - 1) + 1 = 2 ^ (m + 2) - 1 := by
          rw [Nat.mul_sub_left_distrib, h2p,
              ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 4) (h2m2 ▸ Nat.mul_le_mul_left 4 h2m)),
              Nat.sub_add_eq (2 ^ (m + 2) + 1) 1 1, Nat.add_sub_cancel]
        rw [← Nat.sub_add_cancel hpos1]
        change ecaBit 26 (tripleAt (2 * (2 ^ (m + 1) - 1) + 1) (row010 (2 ^ (m + 1) - 1)) j) = _
        rw [hw2]
        exact step26_mod2 (2 ^ (m + 2)) j (h2m2 ▸ Nat.mul_le_mul_left 4 h2m) (by rw [h2m2, show 4 * 2 ^ m = 2 * (2 * 2 ^ m) by rw [← Nat.mul_assoc], Nat.mul_mod_right]) hj _ hlast'
      have hsum' : sumNat (2 ^ (m + 1)) (fun t => rowWeight (2 * t + 1) (row010 t)) = 3 ^ (m + 1) := by
        rw [h2m1]
        change sumNat (2 * 2 ^ m) (fun t => rowWeight (2 * t + 1) (iterECA 26 t)) = 3 ^ (m + 1)
        rw [iterECA_double_sum 26 (2 ^ m) rfl h2m hpow'0]
        change 3 * sumNat (2 ^ m) (fun t => rowWeight (2 * t + 1) (row010 t)) = 3 ^ (m + 1)
        rw [hsum, Nat.pow_succ, Nat.mul_comm]
      exact ⟨hlast', hpow', hsum'⟩
  exact ⟨rowToCone row010, hm7, fun k => by rw [coneBlacks_rowToCone]; exact (hmain k).2.2⟩

private def row011 : Nat → Nat → Bool := iterECA 22

private theorem m7_011_exact : ∃ X, IsM7 3 X ∧ ∀ k ≥ 1, coneBlacks X (2 ^ k) = 4 * 3 ^ (k - 1) := by
  have hm7 : IsM7 3 (rowToCone row011) :=
    rowToCone_isM7 3 row011 rfl (fun t => validStep_of_eca 3 22 (2 * t + 1) (row011 t) (by decide))
  have hmain : ∀ k ≥ 1,
      (∀ j < 2 ^ (k + 1) - 1, row011 (2 ^ k - 1) j = ((j % 4 == 0) || (j % 4 == 1) || (j % 4 == 2))) ∧
      (∀ j < 2 ^ (k + 1) + 1, row011 (2 ^ k) j = ((j == 0) || (j == 2 ^ (k + 1)))) ∧
      sumNat (2 ^ k) (fun t => rowWeight (2 * t + 1) (row011 t)) = 4 * 3 ^ (k - 1) := by
    intro k hk
    induction k with
    | zero => exact absurd hk (Nat.not_le.mpr (by decide))
    | succ m ih =>
      cases m with
      | zero =>
        refine ⟨fun j hj => ?_, fun j hj => ?_, rfl⟩
        · match j, hj with | 0, _ | 1, _ | 2, _ => rfl
        · match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      | succ r =>
        obtain ⟨hlast, hpow, hsum⟩ := ih (Nat.succ_le_succ (Nat.zero_le r))
        have h2r : 1 ≤ 2 ^ r := Nat.pow_pos (by decide : 0 < 2)
        have h2m0 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2m1 : 2 ^ (r + 1 + 1) = 4 * 2 ^ r := by rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
        have h2m2 : 2 ^ (r + 1 + 2) = 8 * 2 ^ r := by rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
        have h2p : 2 * 2 ^ (r + 1) = 2 ^ (r + 1 + 1) := by rw [Nat.pow_succ 2 (r + 1), Nat.mul_comm]
        have hpos0 : 1 ≤ 2 ^ (r + 1) := Nat.le_trans (by decide : 1 ≤ 2) (h2m0 ▸ Nat.mul_le_mul_left 2 h2r)
        have h4_1 : 4 ≤ 2 ^ (r + 1 + 1) := h2m1 ▸ Nat.mul_le_mul_left 4 h2r
        have hpow'0 : ∀ j < 2 * 2 ^ (r + 1) + 1, iterECA 22 (2 ^ (r + 1)) j = ((j == 0) || (j == 2 * 2 ^ (r + 1))) := by
          simpa only [row011, h2p] using hpow
        have hdup := iterECA_double 22 (2 ^ (r + 1)) rfl hpos0 hpow'0
        have hsplit_t : 2 ^ (r + 1 + 1) - 1 = 2 ^ (r + 1) + (2 ^ (r + 1) - 1) := by rw [← h2p, Nat.two_mul, Nat.add_sub_assoc hpos0]
        have hlt_t : 2 ^ (r + 1) - 1 < 2 ^ (r + 1) := Nat.sub_lt hpos0 (by decide : 0 < 1)
        have hwL : 2 * (2 ^ (r + 1) - 1) + 1 = 2 ^ (r + 1 + 1) - 1 := by
          rw [Nat.mul_sub_left_distrib, h2p, ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 4) h4_1),
              Nat.sub_add_eq (2 ^ (r + 1 + 1) + 1) 1 1, Nat.add_sub_cancel]
        have hgap1 : 2 * 2 ^ (r + 1) - 2 * (2 ^ (r + 1) - 1) - 1 = 1 := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_sub]
          symm; apply Nat.eq_sub_of_add_eq
          rw [Nat.add_comm 1 (2 * 2 ^ (r + 1) - 2 + 1), Nat.add_assoc, show 1 + 1 = 2 by rfl, Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hpos0)]
        have hadd1 : 2 ^ (r + 1 + 1) - 1 + 1 = 2 ^ (r + 1 + 1) := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 4) h4_1)
        have h2p2 : 2 * 2 ^ (r + 1 + 1) = 2 ^ (r + 1 + 2) := by
          rw [show r + 1 + 2 = r + 1 + 1 + 1 from rfl, Nat.pow_succ 2 (r + 1 + 1), Nat.mul_comm]
        have hlast' : ∀ j < 2 ^ (r + 1 + 2) - 1,
            row011 (2 ^ (r + 1 + 1) - 1) j = ((j % 4 == 0) || (j % 4 == 1) || (j % 4 == 2)) := by
          intro j hj
          have hj' : j < 2 * (2 ^ (r + 1) + (2 ^ (r + 1) - 1)) + 1 := by
            rw [← hsplit_t, Nat.mul_sub_left_distrib, h2p2,
                ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 8) (h2m2 ▸ Nat.mul_le_mul_left 8 h2r)),
                Nat.sub_add_eq (2 ^ (r + 1 + 2) + 1) 1 1, Nat.add_sub_cancel]; exact hj
          rw [hsplit_t]; change iterECA 22 _ j = _
          rw [hdup (2 ^ (r + 1) - 1) hlt_t j hj']
          unfold concatRow; rw [hgap1, hwL]
          by_cases h1 : j < 2 ^ (r + 1 + 1) - 1
          · simp only [h1, ↓reduceIte]; exact hlast j h1
          · by_cases h2 : j < 2 ^ (r + 1 + 1) - 1 + 1
            · have hje : j = 2 ^ (r + 1 + 1) - 1 := Nat.le_antisymm (Nat.le_of_lt_succ h2) (Nat.le_of_not_lt h1)
              have hm3 : j % 4 = 3 := by
                rw [hje]
                have hsum : (2 ^ (r + 1 + 1) - 1 + 1) % 4 = 0 := by rw [hadd1, h2m1, Nat.mul_mod_right]
                rw [Nat.add_mod] at hsum; have hlt := Nat.mod_lt (2 ^ (r + 1 + 1) - 1) (by decide : 0 < 4)
                generalize (2 ^ (r + 1 + 1) - 1) % 4 = q at hsum hlt; match q, hlt, hsum with | 3, _, _ => rfl
              simp only [h1, h2, hm3, ↓reduceIte]; rfl
            · simp only [h1, h2, ↓reduceIte]
              rw [hadd1]
              change row011 (2 ^ (r + 1) - 1) _ = _
              have hge : 2 ^ (r + 1 + 1) ≤ j := Nat.le_of_not_lt (hadd1 ▸ h2)
              have hsub_lt : j - 2 ^ (r + 1 + 1) < 2 ^ (r + 1 + 1) - 1 := by
                apply Nat.sub_lt_left_of_lt_add hge
                rwa [← Nat.add_sub_assoc (Nat.le_trans (by decide : 1 ≤ 4) h4_1), ← Nat.two_mul, h2p2]
              have hmod : (j - 2 ^ (r + 1 + 1)) % 4 = j % 4 := by
                have : (j - 2 ^ (r + 1 + 1) + 2 ^ (r + 1 + 1)) % 4 = j % 4 := by rw [Nat.sub_add_cancel hge]
                rw [← this, Nat.add_mod, h2m1, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
              rw [hlast (j - 2 ^ (r + 1 + 1)) hsub_lt, hmod]
        have hpow' : ∀ j < 2 ^ (r + 1 + 2) + 1, row011 (2 ^ (r + 1 + 1)) j = ((j == 0) || (j == 2 ^ (r + 1 + 2))) := by
          intro j hj
          have hw2 : 2 * (2 ^ (r + 1 + 1) - 1) + 1 = 2 ^ (r + 1 + 2) - 1 := by
            rw [Nat.mul_sub_left_distrib, h2p2,
                ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 8) (h2m2 ▸ Nat.mul_le_mul_left 8 h2r)),
                Nat.sub_add_eq (2 ^ (r + 1 + 2) + 1) 1 1, Nat.add_sub_cancel]
          rw [← hadd1]
          change ecaBit 22 (tripleAt (2 * (2 ^ (r + 1 + 1) - 1) + 1) (row011 (2 ^ (r + 1 + 1) - 1)) j) = _
          rw [hw2]
          exact step22_mod4 (2 ^ (r + 1 + 2)) j (h2m2 ▸ Nat.mul_le_mul_left 8 h2r)
            (by rw [h2m2, show 8 * 2 ^ r = 4 * (2 * 2 ^ r) by rw [← Nat.mul_assoc], Nat.mul_mod_right]) hj _ hlast'
        have hsum' : sumNat (2 ^ (r + 1 + 1)) (fun t => rowWeight (2 * t + 1) (row011 t)) = 4 * 3 ^ (r + 1) := by
          rw [← h2p]
          change sumNat (2 * 2 ^ (r + 1)) (fun t => rowWeight (2 * t + 1) (iterECA 22 t)) = 4 * 3 ^ (r + 1)
          rw [iterECA_double_sum 22 (2 ^ (r + 1)) rfl hpos0 hpow'0]
          change 3 * sumNat (2 ^ (r + 1)) (fun t => rowWeight (2 * t + 1) (row011 t)) = 4 * 3 ^ (r + 1)
          rw [hsum, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_left_comm 3 4, Nat.mul_comm 3]
        exact ⟨hlast', hpow', hsum'⟩
  exact ⟨rowToCone row011, hm7, fun k hk => by rw [coneBlacks_rowToCone]; exact (hmain k hk).2.2⟩

private def rowL94 : Nat → Nat → Bool
  | 0, j => (j == 0) || (j == 1)
  | t + 1, j => stepECA 94 (2 * t + 2) (rowL94 t) j

private def stepModR94 (t : Nat) (r : Nat → Bool) (j : Nat) : Bool :=
  if (t + 1) % 2 == 0 && j == 2 * t + 1 && tripleAt (2 * t + 1) r j == 6 then false
  else stepECA 94 (2 * t + 1) r j

private def rowR94 : Nat → Nat → Bool
  | 0, j => j == 0
  | t + 1, j => stepModR94 t (rowR94 t) j

private theorem rowL94_dup (N : Nat) (hN : 1 ≤ N)
    (hLpow : ∀ j < 2 * N + 2, rowL94 N j = ((j == 0) || (j == 1) || (j == 2 * N) || (j == 2 * N + 1))) :
    ∀ s < N, ∀ j < 2 * (N + s) + 2,
      rowL94 (N + s) j = concatRow (2 * s + 2) (2 * N - 2 * s - 2) (rowL94 s) (rowL94 s) j := by
  intro s hs
  induction s with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj ⊢
    rw [hLpow j hj]
    unfold concatRow rowL94
    rw [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.add_sub_of_le (Nat.mul_le_mul_left 2 hN)]
    match j with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have n2 : ¬ k + 2 < 2 := Nat.not_lt.mpr (Nat.le_add_left 2 k)
      have n0 : (k + 2 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
      have n1 : (k + 2 == 1) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 k)))
      by_cases h1 : k + 2 < 2 * N
      · have nN : (k + 2 == 2 * N) = false := beq_false_of_ne (Nat.ne_of_lt h1)
        have nN1 : (k + 2 == 2 * N + 1) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt h1))
        simp only [n2, h1, ↓reduceIte, n0, n1, nN, nN1]; rfl
      · have hge : 2 * N ≤ k + 2 := Nat.le_of_not_lt h1
        by_cases hje : k + 2 = 2 * N
        · rw [hje]
          simp only [Nat.not_lt.mpr (Nat.mul_le_mul_left 2 hN), Nat.lt_irrefl, Nat.sub_self, ↓reduceIte,
                     beq_self_eq_true, Bool.or_true, Bool.true_or]
        · have hje1 : k + 2 = 2 * N + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.lt_of_le_of_ne hge (Ne.symm hje))
          rw [hje1]
          simp only [Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_left 2 hN) (Nat.le_succ _)),
                     Nat.not_lt.mpr (Nat.le_succ _), Nat.add_sub_cancel_left, ↓reduceIte,
                     beq_self_eq_true, Bool.or_true]
  | succ u ihu =>
    have hprev := ihu (Nat.lt_of_succ_lt hs)
    intro j _
    have hle : 2 * u + 2 + 2 ≤ 2 * N := by
      have h1 : u + 2 ≤ N := hs
      have h2 := Nat.mul_le_mul_left 2 h1
      rwa [Nat.mul_add] at h2
    have hgap : 2 * N - 2 * u - 2 = (2 * N - 2 * (u + 1) - 2) + 2 := by
      rw [Nat.sub_sub, Nat.sub_sub, Nat.mul_add, Nat.mul_one, Nat.add_right_comm (2 * u) 2 2]
      symm; apply Nat.eq_sub_of_add_eq
      have h2 := Nat.sub_add_cancel hle
      simpa only [Nat.add_assoc, Nat.add_left_comm 2, Nat.add_comm 2] using h2
    have hw : 2 * (N + u) + 2 = (2 * u + 2) + (2 * N - 2 * (u + 1) - 2) + 2 + (2 * u + 2) := by
      rw [Nat.add_assoc (2 * u + 2) _ 2, ← hgap, Nat.sub_sub, Nat.mul_add,
          Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ 2) hle), Nat.add_assoc]
    change stepECA 94 (2 * (N + u) + 2) (rowL94 (N + u)) j = _
    unfold stepECA
    rw [tripleAt_congr (2 * (N + u) + 2) (rowL94 (N + u))
          (concatRow (2 * u + 2) ((2 * N - 2 * (u + 1) - 2) + 2) (rowL94 u) (rowL94 u))
          (fun i hi => by rw [hprev i hi, hgap]) j, hw]
    exact concatRow_stepECA 94 (2 * u + 2) (2 * N - 2 * (u + 1) - 2) (2 * u + 2) rfl (rowL94 u) (rowL94 u) j

private theorem rowL94_spec (k : Nat) :
    (∀ j < 2 ^ (k + 1), rowL94 (2 ^ k - 1) j = true) ∧
    (∀ j < 2 ^ (k + 1) + 2, rowL94 (2 ^ k) j = ((j == 0) || (j == 1) || (j == 2 ^ (k + 1)) || (j == 2 ^ (k + 1) + 1))) ∧
    (∀ t < 2 ^ k, ∀ j < 2 * t + 4, tripleAt (2 * t + 2) (rowL94 t) j ≠ 5) ∧
    sumNat (2 ^ k) (fun t => rowWeight (2 * t + 2) (rowL94 t)) = 2 * 3 ^ k := by
  induction k with
  | zero =>
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun t ht j hj => ?_, rfl⟩
    · match j, hj with | 0, _ | 1, _ => rfl
    · match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    · cases t with
      | zero => match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => decide
      | succ _ => exact absurd ht (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le _)))
  | succ m ih =>
    obtain ⟨hLlast, hLpow, hLno5, hLsum⟩ := ih
    have h2m : 1 ≤ 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
    have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2m2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
    have h2p : 2 * 2 ^ (m + 1) = 2 ^ (m + 2) := by rw [Nat.pow_succ 2 (m + 1), Nat.mul_comm]
    have hLpow0 : ∀ j < 2 * 2 ^ m + 2, rowL94 (2 ^ m) j = ((j == 0) || (j == 1) || (j == 2 * 2 ^ m) || (j == 2 * 2 ^ m + 1)) := by
      simpa only [h2m1] using hLpow
    have hLdup := rowL94_dup (2 ^ m) h2m hLpow0
    have hsplit_t : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by rw [h2m1, Nat.two_mul, Nat.add_sub_assoc h2m]
    have hlt_t : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt h2m (by decide : 0 < 1)
    have hwL : 2 * (2 ^ m - 1) + 2 = 2 ^ (m + 1) := by
      rw [Nat.mul_sub_left_distrib, ← h2m1, Nat.sub_add_cancel (h2m1 ▸ Nat.mul_le_mul_left 2 h2m)]
    have hgap0 : 2 * 2 ^ m - 2 * (2 ^ m - 1) - 2 = 0 := by
      rw [Nat.sub_sub, ← h2m1, hwL, Nat.sub_self]
    have hLlast' : ∀ j < 2 ^ (m + 2), rowL94 (2 ^ (m + 1) - 1) j = true := by
      intro j hj
      have hj' : j < 2 * (2 ^ m + (2 ^ m - 1)) + 2 := by
        rw [← hsplit_t, Nat.mul_sub_left_distrib, h2p, Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 4) (h2m2 ▸ Nat.mul_le_mul_left 4 h2m))]
        exact hj
      rw [hsplit_t, hLdup (2 ^ m - 1) hlt_t j hj']
      unfold concatRow; rw [hgap0, hwL, Nat.add_zero]
      by_cases h1 : j < 2 ^ (m + 1)
      · simp only [h1, ↓reduceIte]; exact hLlast j h1
      · simp only [h1, ↓reduceIte]
        exact hLlast (j - 2 ^ (m + 1)) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (by rwa [← Nat.two_mul, h2p]))
    have hLpow' : ∀ j < 2 ^ (m + 2) + 2,
        rowL94 (2 ^ (m + 1)) j = ((j == 0) || (j == 1) || (j == 2 ^ (m + 2)) || (j == 2 ^ (m + 2) + 1)) := by
      intro j hj
      have hpos1 : 1 ≤ 2 ^ (m + 1) := Nat.le_trans (by decide : 1 ≤ 2) (h2m1 ▸ Nat.mul_le_mul_left 2 h2m)
      have hw2 : 2 * (2 ^ (m + 1) - 1) + 2 = 2 ^ (m + 2) := by
        rw [Nat.mul_sub_left_distrib, h2p, Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 4) (h2m2 ▸ Nat.mul_le_mul_left 4 h2m))]
      rw [← Nat.sub_add_cancel hpos1]
      change ecaBit 94 (tripleAt (2 * (2 ^ (m + 1) - 1) + 2) (rowL94 (2 ^ (m + 1) - 1)) j) = _
      rw [hw2]
      exact eca94_const_true (2 ^ (m + 2)) j (Nat.le_trans (by decide : 2 ≤ 4) (h2m2 ▸ Nat.mul_le_mul_left 4 h2m)) hj _ hLlast'
    have hLno5' : ∀ t < 2 ^ (m + 1), ∀ j < 2 * t + 4, tripleAt (2 * t + 2) (rowL94 t) j ≠ 5 := by
      intro t ht j hj
      by_cases htm : t < 2 ^ m
      · exact hLno5 t htm j hj
      · have hge : 2 ^ m ≤ t := Nat.le_of_not_lt htm
        by_cases hlast_t : t = 2 ^ (m + 1) - 1
        · subst hlast_t
          have hw2 : 2 * (2 ^ (m + 1) - 1) + 2 = 2 ^ (m + 2) := by
            rw [Nat.mul_sub_left_distrib, h2p, Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 4) (h2m2 ▸ Nat.mul_le_mul_left 4 h2m))]
          rw [hw2]
          have hj' : j < 2 ^ (m + 2) + 2 := by
            rw [show 2 * (2 ^ (m + 1) - 1) + 4 = 2 * (2 ^ (m + 1) - 1) + 2 + 2 from rfl, hw2] at hj; exact hj
          exact tripleAt_const_true_ne5 (2 ^ (m + 2)) j (Nat.le_trans (by decide : 2 ≤ 4) (h2m2 ▸ Nat.mul_le_mul_left 4 h2m)) hj' _ hLlast'
        · let s := t - 2 ^ m
          have hts : t = 2 ^ m + s := (Nat.add_sub_of_le hge).symm
          have hlt_last : t < 2 ^ (m + 1) - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_of_add_le ht) hlast_t
          have hs_lt1 : s < 2 ^ m - 1 := by
            apply Nat.sub_lt_left_of_lt_add hge
            rwa [← Nat.add_sub_assoc h2m, ← Nat.two_mul, ← h2m1]
          have hs_lt : s < 2 ^ m := Nat.lt_of_lt_of_le hs_lt1 (Nat.sub_le _ 1)
          have hle : 2 * s + 2 + 2 ≤ 2 * 2 ^ m := by
            have h1 : s + 2 ≤ 2 ^ m := by
              have := Nat.add_lt_add_right hs_lt1 1; rwa [Nat.sub_add_cancel h2m] at this
            have h2 := Nat.mul_le_mul_left 2 h1
            rwa [Nat.mul_add] at h2
          have hgap : 2 * 2 ^ m - 2 * s - 2 = (2 * 2 ^ m - 2 * (s + 1) - 2) + 2 := by
            rw [Nat.sub_sub, Nat.sub_sub, Nat.mul_add, Nat.mul_one, Nat.add_right_comm (2 * s) 2 2]
            symm; apply Nat.eq_sub_of_add_eq
            have h2 := Nat.sub_add_cancel hle
            simpa only [Nat.add_assoc, Nat.add_left_comm 2, Nat.add_comm 2] using h2
          have hw : 2 * (2 ^ m + s) + 2 = (2 * s + 2) + (2 * 2 ^ m - 2 * (s + 1) - 2) + 2 + (2 * s + 2) := by
            rw [Nat.add_assoc (2 * s + 2) _ 2, ← hgap, Nat.sub_sub, Nat.mul_add,
                Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ 2) hle), Nat.add_assoc]
          rw [hts] at hj ⊢
          rw [tripleAt_congr (2 * (2 ^ m + s) + 2) (rowL94 (2 ^ m + s))
                (concatRow (2 * s + 2) ((2 * 2 ^ m - 2 * (s + 1) - 2) + 2) (rowL94 s) (rowL94 s))
                (fun i hi => by rw [hLdup s hs_lt i hi, hgap]) j, hw]
          by_cases hjL : j < (2 * s + 2) + 2
          · rw [concatRow_tripleAt_left _ _ _ _ _ j hjL]; exact hLno5 s hs_lt j hjL
          · by_cases hjM : j < (2 * s + 2) + 2 + (2 * 2 ^ m - 2 * (s + 1) - 2)
            · rw [concatRow_tripleAt_mid _ _ _ _ _ j hjL hjM]; decide
            · rw [concatRow_tripleAt_right _ _ _ _ _ j hjM]
              have hj_lt : j - ((2 * s + 2) + 2 + (2 * 2 ^ m - 2 * (s + 1) - 2)) < 2 * s + 4 := by
                apply Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hjM)
                have htot : (2 * s + 2) + 2 + (2 * 2 ^ m - 2 * (s + 1) - 2) + (2 * s + 4) = 2 * (2 ^ m + s) + 4 := by
                  rw [Nat.add_right_comm (2 * s + 2) 2, show 2 * s + 4 = (2 * s + 2) + 2 from rfl,
                      ← Nat.add_assoc _ (2 * s + 2) 2, ← hw]
                rwa [htot]
              exact hLno5 s hs_lt _ hj_lt
    have hLsum' : sumNat (2 ^ (m + 1)) (fun t => rowWeight (2 * t + 2) (rowL94 t)) = 2 * 3 ^ (m + 1) := by
      rw [h2m1, Nat.two_mul, sumNat_add, hLsum]
      have hwt : ∀ s < 2 ^ m, rowWeight (2 * (2 ^ m + s) + 2) (rowL94 (2 ^ m + s)) =
          rowWeight (2 * s + 2) (rowL94 s) + rowWeight (2 * s + 2) (rowL94 s) := by
        intro s hs
        have hle : 2 * s + 2 ≤ 2 * 2 ^ m := by
          have h1 : s + 1 ≤ 2 ^ m := hs
          have := Nat.mul_le_mul_left 2 h1; rwa [Nat.mul_add, Nat.mul_one] at this
        have hw : 2 * (2 ^ m + s) + 2 = (2 * s + 2) + (2 * 2 ^ m - 2 * s - 2) + (2 * s + 2) := by
          rw [Nat.sub_sub, Nat.mul_add, Nat.add_sub_of_le hle, Nat.add_assoc]
        rw [← concatRow_weight (2 * s + 2) (2 * 2 ^ m - 2 * s - 2) (2 * s + 2) (rowL94 s) (rowL94 s), ← hw]
        exact sumNat_congr _ _ _ (fun j hj => by rw [hLdup s hs j hj])
      rw [sumNat_congr _ _ _ hwt, total_add, hLsum, Nat.pow_succ, Nat.mul_comm (3 ^ m) 3,
          ← Nat.mul_assoc, show 2 * 3 * 3 ^ m = 2 * 3 ^ m + (2 * 3 ^ m + 2 * 3 ^ m) by
            rw [Nat.mul_assoc 2 3, ← Nat.mul_add, ← Nat.mul_add, show 3 * 3 ^ m = 3 ^ m + (3 ^ m + 3 ^ m) by
              rw [show (3 : Nat) = 1 + (1 + 1) by rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]]]
    exact ⟨hLlast', hLpow', hLno5', hLsum'⟩

private def InvR94 (k : Nat) : Prop :=
  (∀ j < 2 ^ (k + 1) - 1, rowR94 (2 ^ k - 1) j = true) ∧
  (∀ j < 2 ^ (k + 1) + 1, rowR94 (2 ^ k) j = ((j == 0) || (j == 1) || (j == 2 ^ (k + 1)))) ∧
  (∀ t < 2 ^ k, ∀ j < 2 * t + 3, tripleAt (2 * t + 1) (rowR94 t) j ≠ 5) ∧
  sumNat (2 ^ k) (fun t => rowWeight (2 * t + 1) (rowR94 t)) = 2 * 3 ^ k - 2 ^ k

private theorem invR94_dup (m : Nat)
    (hRpow : ∀ j < 2 ^ (m + 1) + 1, rowR94 (2 ^ m) j = ((j == 0) || (j == 1) || (j == 2 ^ (m + 1)))) :
    ∀ s < 2 ^ m, ∀ j < 2 * (2 ^ m + s) + 1,
      rowR94 (2 ^ m + s) j = concatRow (2 * s + 2) (2 ^ (m + 1) - 2 * s - 2) (rowL94 s) (rowR94 s) j := by
  have h2m : 1 ≤ 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
  have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  intro s hs
  induction s with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj ⊢
    rw [hRpow j (h2m1.symm ▸ hj)]
    unfold concatRow rowL94 rowR94
    rw [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.add_sub_of_le (h2m1 ▸ Nat.mul_le_mul_left 2 h2m)]
    match j with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have n2 : ¬ k + 2 < 2 := Nat.not_lt.mpr (Nat.le_add_left 2 k)
      have n0 : (k + 2 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
      have n1 : (k + 2 == 1) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 k)))
      by_cases h1 : k + 2 < 2 ^ (m + 1)
      · simp only [n2, h1, ↓reduceIte, n0, n1, beq_false_of_ne (Nat.ne_of_lt h1)]; rfl
      · have hje : k + 2 = 2 ^ (m + 1) := Nat.le_antisymm (Nat.le_of_lt_succ (h2m1.symm ▸ hj)) (Nat.le_of_not_lt h1)
        rw [hje]
        simp only [Nat.not_lt.mpr (h2m1 ▸ Nat.mul_le_mul_left 2 h2m), Nat.lt_irrefl, Nat.sub_self, ↓reduceIte,
                   beq_self_eq_true, Bool.or_true]
  | succ u ihu =>
    have hprev := ihu (Nat.lt_of_succ_lt hs)
    intro j _
    have hle : 2 * u + 2 + 2 ≤ 2 ^ (m + 1) := by
      have h1 : u + 2 ≤ 2 ^ m := hs
      have h2 := Nat.mul_le_mul_left 2 h1
      rwa [Nat.mul_add, ← h2m1] at h2
    have hgap : 2 ^ (m + 1) - 2 * u - 2 = (2 ^ (m + 1) - 2 * (u + 1) - 2) + 2 := by
      rw [Nat.sub_sub, Nat.sub_sub, Nat.mul_add, Nat.mul_one, Nat.add_right_comm (2 * u) 2 2]
      symm; apply Nat.eq_sub_of_add_eq
      have h2 := Nat.sub_add_cancel hle
      simpa only [Nat.add_assoc, Nat.add_left_comm 2, Nat.add_comm 2] using h2
    have hw : 2 * (2 ^ m + u) + 1 = (2 * u + 2) + (2 ^ (m + 1) - 2 * (u + 1) - 2) + 2 + (2 * u + 1) := by
      rw [Nat.add_assoc (2 * u + 2) _ 2, ← hgap, Nat.sub_sub, Nat.mul_add, ← h2m1,
          Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ 2) hle), Nat.add_assoc]
    have hcongr := tripleAt_congr (2 * (2 ^ m + u) + 1) (rowR94 (2 ^ m + u))
      (concatRow (2 * u + 2) ((2 ^ (m + 1) - 2 * (u + 1) - 2) + 2) (rowL94 u) (rowR94 u))
      (fun i hi => by rw [hprev i hi, hgap]) j
    change stepModR94 (2 ^ m + u) (rowR94 (2 ^ m + u)) j = _
    unfold stepModR94
    rw [hcongr]
    have hsub_eq : 2 * (u + 1) + 2 + (2 ^ (m + 1) - 2 * (u + 1) - 2) = 2 ^ (m + 1) := by
      rw [Nat.sub_sub, Nat.add_sub_of_le (by rw [Nat.mul_add, Nat.mul_one]; exact hle)]
    have hsub_eq2 : (2 * u + 2) + 2 + (2 ^ (m + 1) - 2 * (u + 1) - 2) = 2 ^ (m + 1) := by
      rw [show (2 * u + 2) + 2 = 2 * (u + 1) + 2 by rw [Nat.mul_add, Nat.mul_one], hsub_eq]
    have hlen_u1 : 2 * (u + 1) + 2 = (2 * u + 2) + 2 := by rw [Nat.mul_add, Nat.mul_one]
    by_cases hjL : j < (2 * u + 2) + 2
    · have hjlt : j < 2 * (2 ^ m + u) + 1 :=
        Nat.lt_of_lt_of_le hjL (Nat.le_trans hle (by rw [h2m1, Nat.mul_add]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))
      have hbeq : (j == 2 * (2 ^ m + u) + 1) = false := beq_false_of_ne (Nat.ne_of_lt hjlt)
      rw [hbeq, Bool.and_false, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepECA
      rw [hcongr, hw, concatRow_tripleAt_left _ _ _ _ _ j hjL]
      simp only [concatRow, hlen_u1, hjL, ↓reduceIte, rowL94, stepECA]
    · by_cases hjM : j < (2 * u + 2) + 2 + (2 ^ (m + 1) - 2 * (u + 1) - 2)
      · have hjlt : j < 2 * (2 ^ m + u) + 1 := by
          rw [hsub_eq2] at hjM
          exact Nat.lt_of_lt_of_le hjM (by rw [h2m1, Nat.mul_add]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
        have hbeq : (j == 2 * (2 ^ m + u) + 1) = false := beq_false_of_ne (Nat.ne_of_lt hjlt)
        rw [hbeq, Bool.and_false, Bool.false_and]
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold stepECA
        rw [hcongr, hw, concatRow_tripleAt_mid _ _ _ _ _ j hjL hjM]
        simp only [concatRow, hlen_u1, hjL, hjM, ↓reduceIte]; rfl
      · simp only [concatRow, hlen_u1, hjL, hjM, ↓reduceIte]
        have htr_r : tripleAt (2 * (2 ^ m + u) + 1)
            (concatRow (2 * u + 2) ((2 ^ (m + 1) - 2 * (u + 1) - 2) + 2) (rowL94 u) (rowR94 u)) j =
            tripleAt (2 * u + 1) (rowR94 u) (j - ((2 * u + 2) + 2 + (2 ^ (m + 1) - 2 * (u + 1) - 2))) := by
          rw [hw]; exact concatRow_tripleAt_right _ _ _ _ _ j hjM
        have hmod2' : (2 ^ m + u + 1) % 2 = (u + 1) % 2 := by
          cases m with
          | zero => exact absurd hs (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le u)))
          | succ r => rw [Nat.pow_succ, Nat.mul_comm, Nat.add_assoc, Nat.mul_add_mod_self_left]
        have hge2m1 : 2 ^ (m + 1) ≤ j := by rw [← hsub_eq2]; exact Nat.le_of_not_lt hjM
        have hjeq : (j == 2 * (2 ^ m + u) + 1) = (j - 2 ^ (m + 1) == 2 * u + 1) := by
          rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
          rw [Nat.mul_add, ← h2m1, Nat.add_assoc]
          exact ⟨fun h => by rw [h, Nat.add_sub_cancel_left], fun h => by rw [← h, Nat.add_sub_of_le hge2m1]⟩
        rw [hsub_eq2] at htr_r ⊢
        unfold rowR94 stepModR94 stepECA
        rw [hcongr, htr_r, hmod2', hjeq]

private theorem invR94_step (m : Nat) (hinv : InvR94 m) : InvR94 (m + 1) := by
  obtain ⟨hRlast, hRpow, hRno5, hRsum⟩ := hinv
  have h2m : 1 ≤ 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
  have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2m2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
  have h2p : 2 * 2 ^ (m + 1) = 2 ^ (m + 2) := by rw [Nat.pow_succ 2 (m + 1), Nat.mul_comm]
  have h4_2 : 4 ≤ 2 ^ (m + 2) := h2m2 ▸ Nat.mul_le_mul_left 4 h2m
  have hRdup := invR94_dup m hRpow
  have hsplit_t : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by rw [h2m1, Nat.two_mul, Nat.add_sub_assoc h2m]
  have hlt_t : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt h2m (by decide : 0 < 1)
  have hwL : 2 * (2 ^ m - 1) + 2 = 2 ^ (m + 1) := by
    rw [Nat.mul_sub_left_distrib, ← h2m1, Nat.sub_add_cancel (h2m1 ▸ Nat.mul_le_mul_left 2 h2m)]
  have hgap0 : 2 ^ (m + 1) - 2 * (2 ^ m - 1) - 2 = 0 := by rw [Nat.sub_sub, hwL, Nat.sub_self]
  have hw_m1 : 2 * (2 ^ (m + 1) - 1) + 1 = 2 ^ (m + 2) - 1 := by
    rw [Nat.mul_sub_left_distrib, h2p, ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 4) h4_2),
        Nat.sub_add_eq (2 ^ (m + 2) + 1) 1 1, Nat.add_sub_cancel]
  have hRlast' : ∀ j < 2 ^ (m + 2) - 1, rowR94 (2 ^ (m + 1) - 1) j = true := by
    intro j hj
    rw [hsplit_t, hRdup (2 ^ m - 1) hlt_t j (by rw [← hsplit_t, hw_m1]; exact hj)]
    unfold concatRow; rw [hgap0, hwL, Nat.add_zero]
    by_cases h1 : j < 2 ^ (m + 1)
    · simp only [h1, ↓reduceIte]; exact (rowL94_spec m).1 j h1
    · simp only [h1, ↓reduceIte]
      have hsub_lt : j - 2 ^ (m + 1) < 2 ^ (m + 1) - 1 := by
        apply Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1)
        rwa [← Nat.add_sub_assoc (Nat.le_trans (by decide : 1 ≤ 2) (h2m1 ▸ Nat.mul_le_mul_left 2 h2m)), ← Nat.two_mul, h2p]
      exact hRlast (j - 2 ^ (m + 1)) hsub_lt
  have hRpow' : ∀ j < 2 ^ (m + 2) + 1,
      rowR94 (2 ^ (m + 1)) j = ((j == 0) || (j == 1) || (j == 2 ^ (m + 2))) := by
    intro j hj
    have hpos1 : 1 ≤ 2 ^ (m + 1) := Nat.le_trans (by decide : 1 ≤ 2) (h2m1 ▸ Nat.mul_le_mul_left 2 h2m)
    have hadd1 : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpos1
    have hadd2 : 2 ^ (m + 2) - 1 + 1 = 2 ^ (m + 2) := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 4) h4_2)
    rw [← hadd1]
    change stepModR94 (2 ^ (m + 1) - 1) (rowR94 (2 ^ (m + 1) - 1)) j = _
    unfold stepModR94 stepECA
    rw [hw_m1, hadd1, show 2 ^ (m + 1) % 2 = 0 by rw [h2m1, Nat.mul_mod_right]]
    simp only [beq_self_eq_true, Bool.true_and]
    have hj' : j < 2 ^ (m + 2) - 1 + 2 := by
      rw [show 2 ^ (m + 2) - 1 + 2 = 2 ^ (m + 2) - 1 + 1 + 1 from rfl, hadd2]; exact hj
    have hmod := modR94_const_true (2 ^ (m + 2) - 1) j (Nat.le_sub_of_add_le (Nat.le_trans (by decide : 2 + 1 ≤ 4) h4_2))
      hj' _ hRlast'
    rwa [hadd2] at hmod
  have hRno5' : ∀ t < 2 ^ (m + 1), ∀ j < 2 * t + 3, tripleAt (2 * t + 1) (rowR94 t) j ≠ 5 := by
    intro t ht j hj
    by_cases htm : t < 2 ^ m
    · exact hRno5 t htm j hj
    · have hge : 2 ^ m ≤ t := Nat.le_of_not_lt htm
      by_cases hlast_t : t = 2 ^ (m + 1) - 1
      · subst hlast_t
        rw [hw_m1]
        have hj' : j < 2 ^ (m + 2) - 1 + 2 := by
          rw [show 2 * (2 ^ (m + 1) - 1) + 3 = 2 * (2 ^ (m + 1) - 1) + 1 + 2 from rfl, hw_m1] at hj; exact hj
        exact tripleAt_const_true_ne5 (2 ^ (m + 2) - 1) j (Nat.le_sub_of_add_le (Nat.le_trans (by decide : 2 + 1 ≤ 4) h4_2)) hj' _ hRlast'
      · let s := t - 2 ^ m
        have hts : t = 2 ^ m + s := (Nat.add_sub_of_le hge).symm
        have hlt_last : t < 2 ^ (m + 1) - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_of_add_le ht) hlast_t
        have hs_lt1 : s < 2 ^ m - 1 := by
          apply Nat.sub_lt_left_of_lt_add hge
          rwa [← Nat.add_sub_assoc h2m, ← Nat.two_mul, ← h2m1]
        have hs_lt : s < 2 ^ m := Nat.lt_of_lt_of_le hs_lt1 (Nat.sub_le _ 1)
        have hle : 2 * s + 2 + 2 ≤ 2 ^ (m + 1) := by
          have h1 : s + 2 ≤ 2 ^ m := by
            have := Nat.add_lt_add_right hs_lt1 1; rwa [Nat.sub_add_cancel h2m] at this
          have h2 := Nat.mul_le_mul_left 2 h1
          rwa [Nat.mul_add, ← h2m1] at h2
        have hgap : 2 ^ (m + 1) - 2 * s - 2 = (2 ^ (m + 1) - 2 * (s + 1) - 2) + 2 := by
          rw [Nat.sub_sub, Nat.sub_sub, Nat.mul_add, Nat.mul_one, Nat.add_right_comm (2 * s) 2 2]
          symm; apply Nat.eq_sub_of_add_eq
          have h2 := Nat.sub_add_cancel hle
          simpa only [Nat.add_assoc, Nat.add_left_comm 2, Nat.add_comm 2] using h2
        have hw : 2 * (2 ^ m + s) + 1 = (2 * s + 2) + (2 ^ (m + 1) - 2 * (s + 1) - 2) + 2 + (2 * s + 1) := by
          rw [Nat.add_assoc (2 * s + 2) _ 2, ← hgap, Nat.sub_sub, Nat.mul_add, ← h2m1,
              Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ 2) hle), Nat.add_assoc]
        rw [hts] at hj ⊢
        rw [tripleAt_congr (2 * (2 ^ m + s) + 1) (rowR94 (2 ^ m + s))
              (concatRow (2 * s + 2) ((2 ^ (m + 1) - 2 * (s + 1) - 2) + 2) (rowL94 s) (rowR94 s))
              (fun i hi => by rw [hRdup s hs_lt i hi, hgap]) j, hw]
        by_cases hjL : j < (2 * s + 2) + 2
        · rw [concatRow_tripleAt_left _ _ _ _ _ j hjL]; exact (rowL94_spec m).2.2.1 s hs_lt j hjL
        · by_cases hjM : j < (2 * s + 2) + 2 + (2 ^ (m + 1) - 2 * (s + 1) - 2)
          · rw [concatRow_tripleAt_mid _ _ _ _ _ j hjL hjM]; decide
          · rw [concatRow_tripleAt_right _ _ _ _ _ j hjM]
            have hj_lt : j - ((2 * s + 2) + 2 + (2 ^ (m + 1) - 2 * (s + 1) - 2)) < 2 * s + 3 := by
              apply Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hjM)
              have htot : (2 * s + 2) + 2 + (2 ^ (m + 1) - 2 * (s + 1) - 2) + (2 * s + 3) = 2 * (2 ^ m + s) + 3 := by
                rw [Nat.add_right_comm (2 * s + 2) 2, show 2 * s + 3 = (2 * s + 1) + 2 from rfl,
                    ← Nat.add_assoc _ (2 * s + 1) 2, ← hw]
              rwa [htot]
            exact hRno5 s hs_lt _ hj_lt
  have hRsum' : sumNat (2 ^ (m + 1)) (fun t => rowWeight (2 * t + 1) (rowR94 t)) = 2 * 3 ^ (m + 1) - 2 ^ (m + 1) := by
    rw [h2m1, Nat.two_mul, sumNat_add, hRsum]
    have h2nd : sumNat (2 ^ m) (fun s => rowWeight (2 * (2 ^ m + s) + 1) (rowR94 (2 ^ m + s))) =
                sumNat (2 ^ m) (fun s => rowWeight (2 * s + 2) (rowL94 s)) +
                sumNat (2 ^ m) (fun s => rowWeight (2 * s + 1) (rowR94 s)) := by
      have hwt : ∀ s < 2 ^ m, rowWeight (2 * (2 ^ m + s) + 1) (rowR94 (2 ^ m + s)) =
          rowWeight (2 * s + 2) (rowL94 s) + rowWeight (2 * s + 1) (rowR94 s) := by
        intro s hs
        have hle : 2 * s + 2 ≤ 2 ^ (m + 1) := by
          have h1 : s + 1 ≤ 2 ^ m := hs
          have := Nat.mul_le_mul_left 2 h1; rwa [Nat.mul_add, Nat.mul_one, ← h2m1] at this
        have hw : 2 * (2 ^ m + s) + 1 = (2 * s + 2) + (2 ^ (m + 1) - 2 * s - 2) + (2 * s + 1) := by
          rw [Nat.sub_sub, Nat.mul_add, ← h2m1, Nat.add_sub_of_le hle, Nat.add_assoc]
        rw [← concatRow_weight (2 * s + 2) (2 ^ (m + 1) - 2 * s - 2) (2 * s + 1) (rowL94 s) (rowR94 s), ← hw]
        exact sumNat_congr _ _ _ (fun j hj => by rw [hRdup s hs j hj])
      rw [sumNat_congr _ _ _ hwt, total_add]
    rw [h2nd, (rowL94_spec m).2.2.2, hRsum]
    have hle : 2 ^ m ≤ 2 * 3 ^ m := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m) (Nat.le_mul_of_pos_left _ (by decide))
    rw [Nat.pow_succ 3, Nat.mul_comm (3 ^ m) 3]
    apply Nat.eq_sub_of_add_eq
    have hsum2 : (2 * 3 ^ m - 2 ^ m) + (2 * 3 ^ m + (2 * 3 ^ m - 2 ^ m)) + (2 ^ m + 2 ^ m) =
                 ((2 * 3 ^ m - 2 ^ m) + 2 ^ m) + (2 * 3 ^ m + ((2 * 3 ^ m - 2 ^ m) + 2 ^ m)) :=
      (fun a b c : Nat => by omega : ∀ a b c : Nat, a + (b + a) + (c + c) = (a + c) + (b + (a + c)))
        (2 * 3 ^ m - 2 ^ m) (2 * 3 ^ m) (2 ^ m)
    rw [hsum2, Nat.sub_add_cancel hle,
        show 2 * (3 * 3 ^ m) = 2 * 3 ^ m + (2 * 3 ^ m + 2 * 3 ^ m) by
          rw [← Nat.mul_add, ← Nat.mul_add, show 3 * 3 ^ m = 3 ^ m + (3 ^ m + 3 ^ m) by
            rw [show (3 : Nat) = 1 + (1 + 1) by rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]]]
  exact ⟨hRlast', hRpow', hRno5', hRsum'⟩

private theorem m7_110_exact : ∃ X, IsM7 6 X ∧ ∀ k : Nat, coneBlacks X (2 ^ k) = 2 * 3 ^ k - 2 ^ k := by
  have hR : ∀ k : Nat, InvR94 k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun t ht j hj => ?_, by decide⟩
      · have : j = 0 := by omega
        subst this; decide
      · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      · have ht0 : t = 0 := by omega
        subst ht0
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
    | succ m ih => exact invR94_step m ih
  have hm7 : IsM7 6 (rowToCone rowR94) := by
    apply rowToCone_isM7 6 rowR94 rfl
    intro t j hj hne
    have hlt_pow : t < 2 ^ (t + 1) := Nat.lt_trans (Nat.lt_succ_self t) Nat.lt_two_pow_self
    have hno5 : tripleAt (2 * t + 1) (rowR94 t) j ≠ 5 := (hR (t + 1)).2.2.1 t hlt_pow j hj
    change stepModR94 t (rowR94 t) j = r30Bit (tripleAt (2 * t + 1) (rowR94 t) j)
    unfold stepModR94 stepECA
    cases h6 : (tripleAt (2 * t + 1) (rowR94 t) j == 6)
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hagree : ∀ tr < 8, tr ≠ 5 → tr ≠ 6 → ecaBit 94 tr = r30Bit tr := by decide
      exact hagree _ (tripleAt_lt8 _ _ _) hno5 hne
    · exfalso; exact hne (beq_iff_eq.mp h6)
  exact ⟨rowToCone rowR94, hm7, fun k => by rw [coneBlacks_rowToCone]; exact (hR k).2.2.2⟩

/-- Exact closed-form cone black counts for the relaxations omitting triples `4` (`100`, Rule 14),
`2` (`010`, Rule 26), `3` (`011`, Rule 22), and `6` (`110`, modified Rule 94). -/
theorem rule30_M7_det_and_mod94_closed_forms :
    (∃ X, IsM7 4 X ∧ ∀ T ≥ 1, coneBlacks X T = 2 * T - 1) ∧
    (∃ X, IsM7 2 X ∧ ∀ k : Nat, coneBlacks X (2 ^ k) = 3 ^ k) ∧
    (∃ X, IsM7 3 X ∧ ∀ k ≥ 1, coneBlacks X (2 ^ k) = 4 * 3 ^ (k - 1)) ∧
    (∃ X, IsM7 6 X ∧ ∀ k : Nat, coneBlacks X (2 ^ k) = 2 * 3 ^ k - 2 ^ k) :=
  ⟨m7_100_exact, m7_010_exact, m7_011_exact, m7_110_exact⟩

/-! ### Recursive witnesses for `b = 1` (`001`) and `b = 0` (`000`) -/

private def r001 (t : Nat) : Nat → Bool :=
  if h0 : t = 0 then fun d => d == 0
  else if h1 : t = 1 then fun d => d < 3
  else
    let k := Nat.log2 t
    let s := t - 2 ^ k
    let L := 3 * 2 ^ (k - 1)
    have hlt : s < t := by
      have hle : 2 ^ k ≤ t := (Nat.le_log2 (by omega)).mp (Nat.le_refl k)
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
      omega
    fun d => if d < L then r001 s d else if d < 2 * L then r001 s (d - L) else false
termination_by t

private def row001 (t j : Nat) : Bool :=
  if j ≤ 2 * t then r001 t (2 * t - j) else false

private theorem r001_zero (d : Nat) : r001 0 d = (d == 0) := by unfold r001; rfl
private theorem r001_one (d : Nat) : r001 1 d = decide (d < 3) := by unfold r001; rfl

private theorem r001_block (k s d : Nat) (hk : 1 ≤ k) (hs : s < 2 ^ k) :
    r001 (2 ^ k + s) d =
      if d < 3 * 2 ^ (k - 1) then r001 s d
      else if d < 2 * (3 * 2 ^ (k - 1)) then r001 s (d - 3 * 2 ^ (k - 1))
      else false := by
  have hge2 : 2 ≤ 2 ^ k + s := by
    have : 2 ≤ 2 ^ k := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    omega
  rw [r001]
  simp only [show 2 ^ k + s ≠ 0 by omega, show 2 ^ k + s ≠ 1 by omega, ↓reduceDIte,
             log2_pow2_add k s hs, Nat.add_sub_cancel_left]

private def tripleR (r : Nat → Bool) (d : Nat) : Nat :=
  tripleOf (r d) (if 1 ≤ d then r (d - 1) else false) (if 2 ≤ d then r (d - 2) else false)

private theorem tripleAt_row001 (t j : Nat) (hj : j < 2 * t + 3)
    (hsupp : ∀ d ≥ 2 * t + 1, r001 t d = false) :
    tripleAt (2 * t + 1) (row001 t) j = tripleR (r001 t) (2 * t + 2 - j) := by
  unfold tripleAt tripleR rowAt row001
  congr 1
  · by_cases h2 : 2 ≤ j
    · simp only [h2, ↓reduceIte, show j - 2 < 2 * t + 1 by omega, show j - 2 ≤ 2 * t by omega]
      congr 1; omega
    · simp only [h2, ↓reduceIte]
      exact (hsupp (2 * t + 2 - j) (by omega)).symm
  · by_cases h1 : 1 ≤ j
    · by_cases hlt : j - 1 < 2 * t + 1
      · simp only [h1, hlt, ↓reduceIte, show j - 1 ≤ 2 * t by omega, show 1 ≤ 2 * t + 2 - j by omega]
        congr 1; omega
      · have hje : j = 2 * t + 2 := by omega
        subst hje; simp
    · simp only [h1, ↓reduceIte, show 1 ≤ 2 * t + 2 - j by omega]
      exact (hsupp (2 * t + 2 - j - 1) (by omega)).symm
  · by_cases hlt : j < 2 * t + 1
    · simp only [hlt, ↓reduceIte, show j ≤ 2 * t by omega, show 2 ≤ 2 * t + 2 - j by omega]
      congr 1; omega
    · simp only [hlt, show ¬ (2 ≤ 2 * t + 2 - j) by omega, ↓reduceIte]

private theorem r001_support_cone (t : Nat) : ∀ d ≥ 2 * t + 1, r001 t d = false := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro d hd
    by_cases h0 : t = 0
    · subst h0; rw [r001_zero]; simp [show d ≠ 0 by omega]
    · by_cases h1 : t = 1
      · subst h1; rw [r001_one]; simp [show ¬ (d < 3) by omega]
      · let k := Nat.log2 t
        have hk1 : 1 ≤ k := by
          have : 2 ^ 1 ≤ t := by omega
          exact (Nat.le_log2 (by omega)).mpr this
        have hle : 2 ^ k ≤ t := (Nat.le_log2 (by omega)).mp (Nat.le_refl k)
        have hlt : t < 2 ^ (k + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self k)
        let s := t - 2 ^ k
        have hts : t = 2 ^ k + s := by omega
        have hs : s < 2 ^ k := by rw [Nat.pow_succ] at hlt; omega
        have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
          omega
        rw [hts, r001_block k s d hk1 hs]
        have hdL : ¬ (d < 3 * 2 ^ (k - 1)) := by omega
        by_cases h2L : d < 2 * (3 * 2 ^ (k - 1))
        · simp only [hdL, h2L, ↓reduceIte]
          exact ih s (by omega) (d - 3 * 2 ^ (k - 1)) (by omega)
        · simp [hdL, h2L]

private theorem r001_seam_step (L d : Nat) (hL : 3 ≤ L) (f : Nat → Bool)
    (hcur : ∀ x, f x = decide (x < L)) (hne : tripleR f d ≠ 1) :
    ((d == 0) || (d == L)) = r30Bit (tripleR f d) := by
  unfold tripleR at hne ⊢
  rw [hcur d] at hne ⊢
  by_cases hd0 : d = 0
  · subst hd0; simp [show 0 < L by omega, tripleOf, r30Bit]
  · by_cases hd1 : d = 1
    · subst hd1; simp [show 1 < L by omega, hcur 0, show 0 < L by omega, tripleOf, r30Bit, show 1 ≠ L by omega]
    · simp only [show 1 ≤ d by omega, show 2 ≤ d by omega, ↓reduceIte, hcur (d - 1), hcur (d - 2)] at hne ⊢
      by_cases hlt1 : d < L
      · simp [hlt1, show d - 1 < L by omega, show d - 2 < L by omega, tripleOf, r30Bit, hd0, show d ≠ L by omega]
      · by_cases hde : d = L
        · subst d; simp [show ¬ (L < L) by omega, show L - 1 < L by omega, show L - 2 < L by omega, tripleOf, r30Bit]
        · by_cases hde1 : d = L + 1
          · subst hde1
            exfalso; apply hne
            simp [show ¬ (L + 1 < L) by omega, show ¬ (L < L) by omega,
                  show L + 1 - 2 = L - 1 by omega, show L - 1 < L by omega, tripleOf]
          · simp [show ¬ (d < L) by omega, show ¬ (d - 1 < L) by omega, show ¬ (d - 2 < L) by omega, tripleOf, r30Bit, hd0, hde]

private theorem r001_step_block (r s d : Nat) (hs : s ≤ 2 ^ (r + 1) - 2)
    (hsupp2 : ∀ s ≤ 2 ^ (r + 1) - 2, ∀ d ≥ 3 * 2 ^ r - 2, r001 s d = false)
    (hstep : ∀ t < 2 ^ (r + 1), ∀ d, tripleR (r001 t) d ≠ 1 → r001 (t + 1) d = r30Bit (tripleR (r001 t) d))
    (hne : tripleR (r001 (2 ^ (r + 1) + s)) d ≠ 1) :
    r001 (2 ^ (r + 1) + s + 1) d = r30Bit (tripleR (r001 (2 ^ (r + 1) + s)) d) := by
  have h2r : 1 ≤ 2 ^ r := Nat.pow_pos (by decide : 0 < 2)
  have h2k0 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2_2k0 : 2 ≤ 2 ^ (r + 1) := h2k0 ▸ Nat.mul_le_mul_left 2 h2r
  have h3_2r : 3 ≤ 3 * 2 ^ r := Nat.mul_le_mul_left 3 h2r
  have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
  have hs1_lt : s + 1 < 2 ^ (r + 1) := by
    have := Nat.add_lt_add_right (Nat.lt_of_le_of_lt hs (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) h2_2k0) (by decide : 1 < 2))) 1
    rwa [Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) h2_2k0)] at this
  have hs_lt : s < 2 ^ (r + 1) := Nat.lt_of_succ_lt hs1_lt
  have hblk := fun x => by
    have := r001_block (r + 1) s x hr1 hs_lt
    simp only [Nat.add_sub_cancel] at this
    exact this
  rw [Nat.add_assoc, r001_block (r + 1) (s + 1) d hr1 hs1_lt]
  simp only [Nat.add_sub_cancel]
  by_cases h1 : d < 3 * 2 ^ r
  · have htr1 : tripleR (r001 (2 ^ (r + 1) + s)) d = tripleR (r001 s) d := by
      unfold tripleR
      rw [hblk d]; simp only [h1, ↓reduceIte]
      congr 1
      · by_cases hd1 : 1 ≤ d
        · simp only [hd1, ↓reduceIte, hblk (d - 1), Nat.lt_of_le_of_lt (Nat.sub_le d 1) h1]
        · simp only [hd1, ↓reduceIte]
      · by_cases hd2 : 2 ≤ d
        · simp only [hd2, ↓reduceIte, hblk (d - 2), Nat.lt_of_le_of_lt (Nat.sub_le d 2) h1]
        · simp only [hd2, ↓reduceIte]
    rw [htr1] at hne ⊢
    simp only [h1, ↓reduceIte]
    exact hstep s hs_lt d hne
  · have hgeL : 3 * 2 ^ r ≤ d := Nat.le_of_not_lt h1
    have hd2 : 2 ≤ d := Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 3) h3_2r) hgeL
    have hd1 : 1 ≤ d := Nat.le_of_succ_le hd2
    by_cases h2 : d < 2 * (3 * 2 ^ r)
    · have htr2 : tripleR (r001 (2 ^ (r + 1) + s)) d = tripleR (r001 s) (d - 3 * 2 ^ r) := by
        unfold tripleR
        rw [hblk d]; simp only [h1, h2, ↓reduceIte, hd1, hd2]
        congr 1
        · by_cases hdu1 : 1 ≤ d - 3 * 2 ^ r
          · have hge1 : 3 * 2 ^ r ≤ d - 1 := by
              have := Nat.add_le_add_left hdu1 (3 * 2 ^ r); rw [Nat.add_sub_of_le hgeL] at this; exact Nat.le_sub_of_add_le this
            have n1 : ¬ d - 1 < 3 * 2 ^ r := Nat.not_lt.mpr hge1
            have lt2 : d - 1 < 2 * (3 * 2 ^ r) := Nat.lt_of_le_of_lt (Nat.sub_le d 1) h2
            have eq1 : d - 1 - 3 * 2 ^ r = d - 3 * 2 ^ r - 1 := Nat.sub_right_comm d 1 _
            simp only [hdu1, ↓reduceIte, hblk (d - 1), n1, lt2, eq1]
          · have hd_eq : d = 3 * 2 ^ r := Nat.le_antisymm (Nat.le_of_sub_eq_zero (Nat.lt_one_iff.mp (Nat.lt_of_not_ge hdu1))) hgeL
            have hlt1 : d - 1 < 3 * 2 ^ r := by rw [hd_eq]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3_2r) (by decide : 0 < 1)
            have hge2 : 3 * 2 ^ r - 2 ≤ d - 1 := by rw [hd_eq]; exact Nat.sub_le_sub_left (by decide : 1 ≤ 2) _
            simp only [hdu1, ↓reduceIte, hblk (d - 1), hlt1]
            exact hsupp2 s hs (d - 1) hge2
        · by_cases hdu2 : 2 ≤ d - 3 * 2 ^ r
          · have hge2 : 3 * 2 ^ r ≤ d - 2 := by
              have := Nat.add_le_add_left hdu2 (3 * 2 ^ r); rw [Nat.add_sub_of_le hgeL] at this; exact Nat.le_sub_of_add_le this
            have n1 : ¬ d - 2 < 3 * 2 ^ r := Nat.not_lt.mpr hge2
            have lt2 : d - 2 < 2 * (3 * 2 ^ r) := Nat.lt_of_le_of_lt (Nat.sub_le d 2) h2
            have eq2 : d - 2 - 3 * 2 ^ r = d - 3 * 2 ^ r - 2 := Nat.sub_right_comm d 2 _
            simp only [hdu2, ↓reduceIte, hblk (d - 2), n1, lt2, eq2]
          · have hlt2' : d - 3 * 2 ^ r < 2 := Nat.lt_of_not_ge hdu2
            have hlt2 : d - 2 < 3 * 2 ^ r := by
              apply Nat.sub_lt_left_of_lt_add hd2
              have := Nat.add_lt_add_left hlt2' (3 * 2 ^ r); rwa [Nat.add_sub_of_le hgeL, Nat.add_comm] at this
            have hge2 : 3 * 2 ^ r - 2 ≤ d - 2 := Nat.sub_le_sub_right hgeL 2
            simp only [hdu2, ↓reduceIte, hblk (d - 2), hlt2]
            exact hsupp2 s hs (d - 2) hge2
      rw [htr2] at hne ⊢
      simp only [h1, h2, ↓reduceIte]
      exact hstep s hs_lt (d - 3 * 2 ^ r) hne
    · have hge2L : 2 * (3 * 2 ^ r) ≤ d := Nat.le_of_not_lt h2
      have htr3 : tripleR (r001 (2 ^ (r + 1) + s)) d = 0 := by
        unfold tripleR
        have ha0 : r001 (2 ^ (r + 1) + s) d = false := by rw [hblk d]; simp only [h1, h2, ↓reduceIte]
        have hgeL2 : 3 * 2 ^ r ≤ d - 2 := by
          have : 3 * 2 ^ r + 2 ≤ 2 * (3 * 2 ^ r) := by
            rw [Nat.two_mul]; exact Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 3) h3_2r) _
          exact Nat.le_sub_of_add_le (Nat.le_trans this hge2L)
        have hgeL1 : 3 * 2 ^ r ≤ d - 1 := Nat.le_trans hgeL2 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) d)
        have ha1 : r001 (2 ^ (r + 1) + s) (d - 1) = false := by
          rw [hblk (d - 1)]
          have n1 : ¬ d - 1 < 3 * 2 ^ r := Nat.not_lt.mpr hgeL1
          by_cases hlt1 : d - 1 < 2 * (3 * 2 ^ r)
          · simp only [n1, hlt1, ↓reduceIte]
            have hge_s : 3 * 2 ^ r - 2 ≤ d - 1 - 3 * 2 ^ r := by
              rw [Nat.sub_right_comm]
              exact Nat.le_trans (Nat.sub_le_sub_left (by decide : 1 ≤ 2) _)
                (Nat.sub_le_sub_right (Nat.le_sub_of_add_le (by rwa [Nat.two_mul] at hge2L)) 1)
            exact hsupp2 s hs (d - 1 - 3 * 2 ^ r) hge_s
          · simp only [n1, hlt1, ↓reduceIte]
        have ha2 : r001 (2 ^ (r + 1) + s) (d - 2) = false := by
          rw [hblk (d - 2)]
          have n1 : ¬ d - 2 < 3 * 2 ^ r := Nat.not_lt.mpr hgeL2
          by_cases hlt2 : d - 2 < 2 * (3 * 2 ^ r)
          · simp only [n1, hlt2, ↓reduceIte]
            have hge_s : 3 * 2 ^ r - 2 ≤ d - 2 - 3 * 2 ^ r := by
              rw [Nat.sub_right_comm]
              exact Nat.sub_le_sub_right (Nat.le_sub_of_add_le (by rwa [Nat.two_mul] at hge2L)) 2
            exact hsupp2 s hs (d - 2 - 3 * 2 ^ r) hge_s
          · simp only [n1, hlt2, ↓reduceIte]
        simp only [ha0, ha1, ha2, hd1, hd2, ↓reduceIte]; rfl
      rw [htr3]; simp only [h1, h2, ↓reduceIte]; rfl

private theorem m7_001_exact :
    ∃ X, IsM7 1 X ∧ ∀ k ≥ 1, coneBlacks X (2 ^ (k + 1)) = 4 * 3 ^ k := by
  have hmain : ∀ k ≥ 1,
      (∀ s < 2 ^ k, ∀ d ≥ 3 * 2 ^ (k - 1), r001 s d = false) ∧
      (∀ s ≤ 2 ^ k - 2, ∀ d ≥ 3 * 2 ^ (k - 1) - 2, r001 s d = false) ∧
      (∀ d, r001 (2 ^ k - 1) d = decide (d < 3 * 2 ^ (k - 1))) ∧
      (∀ t < 2 ^ k, ∀ d, tripleR (r001 t) d ≠ 1 → r001 (t + 1) d = r30Bit (tripleR (r001 t) d)) ∧
      sumNat (2 ^ k) (fun t => sumNat (3 * 2 ^ (k - 1)) (fun d => (r001 t d).toNat)) = 4 * 3 ^ (k - 1) := by
    intro k hk
    induction k with
    | zero => exact absurd hk (Nat.not_le.mpr (by decide))
    | succ m ih =>
      cases m with
      | zero =>
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro s hs d hd
          match s, hs with
          | 0, _ => rw [r001_zero]; exact beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hd))
          | 1, _ => rw [r001_one]; exact decide_eq_false (Nat.not_lt.mpr hd)
        · intro s hs d hd
          cases s with
          | zero => rw [r001_zero]; exact beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hd))
          | succ _ => exact absurd hs (Nat.not_le.mpr (Nat.succ_pos _))
        · intro d; exact r001_one d
        · intro t ht d hne
          match t, ht with
          | 0, _ =>
            match d with
            | 0 => rw [r001_one]; unfold tripleR; rw [r001_zero]; rfl
            | 1 => rw [r001_one]; unfold tripleR; rw [r001_zero, r001_zero]; rfl
            | 2 => rw [r001_one]; unfold tripleR; rw [r001_zero, r001_zero, r001_zero]; rfl
            | 3 => rw [r001_one]; unfold tripleR; rw [r001_zero, r001_zero, r001_zero]; rfl
            | j + 4 =>
              rw [r001_one, decide_eq_false (Nat.not_lt.mpr (Nat.le_trans (by decide : 3 ≤ 4) (Nat.le_add_left 4 j)))]
              unfold tripleR; rw [r001_zero, r001_zero, r001_zero]
              have p1 : 1 ≤ j + 4 := Nat.le_add_left 1 (j + 3)
              have p2 : 2 ≤ j + 4 := Nat.le_add_left 2 (j + 2)
              have n0 : (j + 4 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
              have n1 : (j + 4 - 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
              have n2 : (j + 4 - 2 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
              simp only [p1, p2, ↓reduceIte, n0, n1, n2]; rfl
          | 1, _ =>
            have hr2 : r001 2 d = ((d == 0) || (d == 3)) := by
              rw [show (2 : Nat) = 2 ^ 1 + 0 by rfl, r001_block 1 0 d (by decide) (by decide)]
              simp only [r001_zero]
              match d with
              | 0 | 1 | 2 | 3 | 4 | 5 => rfl
              | j + 6 =>
                have n3 : ¬ j + 6 < 3 := Nat.not_lt.mpr (Nat.le_trans (by decide : 3 ≤ 6) (Nat.le_add_left 6 j))
                have n6 : ¬ j + 6 < 6 := Nat.not_lt.mpr (Nat.le_add_left 6 j)
                have ne0 : (j + 6 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
                have ne3 : (j + 6 == 3) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 3 < 6) (Nat.le_add_left 6 j)))
                simp only [n3, n6, ↓reduceIte, ne0, ne3]; rfl
            rw [hr2]
            exact r001_seam_step 3 d (by decide) (r001 1) r001_one hne
        · simp only [show 2 ^ 1 = 2 by rfl, show 3 * 2 ^ (1 - 1) = 3 by rfl, sumNat, r001_zero, r001_one]; rfl
      | succ r =>
        obtain ⟨hsupp, hsupp2, hlast, hstep, hsum⟩ := ih (Nat.succ_le_succ (Nat.zero_le r))
        have h2r : 1 ≤ 2 ^ r := Nat.pow_pos (by decide : 0 < 2)
        have h2k0 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2k1 : 2 ^ (r + 1 + 1) = 4 * 2 ^ r := by rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
        have h2p : 2 * 2 ^ (r + 1) = 2 ^ (r + 1 + 1) := by rw [Nat.pow_succ 2 (r + 1), Nat.mul_comm]
        have hL2 : 2 * (3 * 2 ^ r) = 3 * 2 ^ (r + 1) := by rw [h2k0, Nat.mul_left_comm]
        have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
        have hpos0 : 1 ≤ 2 ^ (r + 1) := Nat.le_trans (by decide : 1 ≤ 2) (h2k0 ▸ Nat.mul_le_mul_left 2 h2r)
        have h2_0 : 2 ≤ 2 ^ (r + 1) := h2k0 ▸ Nat.mul_le_mul_left 2 h2r
        have hL_le : 3 * 2 ^ r ≤ 3 * 2 ^ (r + 1) := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ r))
        have h3_1 : 3 ≤ 3 * 2 ^ (r + 1) := Nat.mul_le_mul_left 3 hpos0
        simp only [Nat.add_sub_cancel] at hsupp hsupp2 hlast hsum ⊢
        have hsplit_t : 2 ^ (r + 1 + 1) - 1 = 2 ^ (r + 1) + (2 ^ (r + 1) - 1) := by rw [← h2p, Nat.two_mul, Nat.add_sub_assoc hpos0]
        have hcur_all : ∀ x, r001 (2 ^ (r + 1 + 1) - 1) x = decide (x < 3 * 2 ^ (r + 1)) := by
          intro x
          rw [hsplit_t, r001_block (r + 1) (2 ^ (r + 1) - 1) x hr1 (Nat.sub_lt hpos0 (by decide : 0 < 1))]
          simp only [Nat.add_sub_cancel]
          by_cases h1 : x < 3 * 2 ^ r
          · simp only [h1, ↓reduceIte, hlast x, decide_true, decide_eq_true (Nat.lt_of_lt_of_le h1 hL_le)]
          · by_cases h2 : x < 2 * (3 * 2 ^ r)
            · have hsub : x - 3 * 2 ^ r < 3 * 2 ^ r := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (by rwa [← Nat.two_mul])
              simp only [h1, h2, ↓reduceIte, hlast (x - 3 * 2 ^ r), decide_eq_true hsub, decide_eq_true (hL2 ▸ h2)]
            · simp only [h1, h2, ↓reduceIte, decide_eq_false (hL2 ▸ h2)]
        refine ⟨?_, ?_, hcur_all, ?_, ?_⟩
        · intro s hs d hd
          by_cases hlt : s < 2 ^ (r + 1)
          · exact hsupp s hlt d (Nat.le_trans hL_le hd)
          · have hge : 2 ^ (r + 1) ≤ s := Nat.le_of_not_lt hlt
            have hs_lt : s - 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.sub_lt_left_of_lt_add hge (by rwa [← Nat.two_mul, h2p])
            rw [← Nat.add_sub_of_le hge, r001_block (r + 1) (s - 2 ^ (r + 1)) d hr1 hs_lt]
            simp only [Nat.add_sub_cancel, Nat.not_lt.mpr (Nat.le_trans hL_le hd), Nat.not_lt.mpr (hL2.symm ▸ hd), ↓reduceIte]
        · intro s hs d hd
          by_cases hlt : s < 2 ^ (r + 1)
          · have hdL : 3 * 2 ^ r ≤ d := by
              have h1 : 3 * 2 ^ r ≤ 3 * 2 ^ (r + 1) - 2 := by
                rw [← hL2, Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 2 ≤ 3) (Nat.mul_le_mul_left 3 h2r))]
                exact Nat.le_add_right _ _
              exact Nat.le_trans h1 hd
            exact hsupp s hlt d hdL
          · have hge : 2 ^ (r + 1) ≤ s := Nat.le_of_not_lt hlt
            have hs_le2 : s - 2 ^ (r + 1) ≤ 2 ^ (r + 1) - 2 := by
              apply Nat.sub_le_of_le_add
              rwa [Nat.add_comm, ← Nat.add_sub_assoc h2_0, ← Nat.two_mul, h2p]
            have hs_lt : s - 2 ^ (r + 1) < 2 ^ (r + 1) :=
              Nat.lt_of_le_of_lt hs_le2 (Nat.sub_lt hpos0 (by decide : 0 < 2))
            rw [← Nat.add_sub_of_le hge, r001_block (r + 1) (s - 2 ^ (r + 1)) d hr1 hs_lt]
            simp only [Nat.add_sub_cancel]
            have hgeL : 3 * 2 ^ r ≤ d := by
              have h1 : 3 * 2 ^ r ≤ 3 * 2 ^ (r + 1) - 2 := by
                rw [← hL2, Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 2 ≤ 3) (Nat.mul_le_mul_left 3 h2r))]
                exact Nat.le_add_right _ _
              exact Nat.le_trans h1 hd
            have n1 : ¬ d < 3 * 2 ^ r := Nat.not_lt.mpr hgeL
            by_cases h2 : d < 2 * (3 * 2 ^ r)
            · simp only [n1, h2, ↓reduceIte]
              have hd_sub : 3 * 2 ^ r - 2 ≤ d - 3 * 2 ^ r := by
                apply Nat.le_sub_of_add_le
                rwa [Nat.add_comm, ← Nat.add_sub_assoc (Nat.le_trans (by decide : 2 ≤ 3) (Nat.mul_le_mul_left 3 h2r)), ← Nat.two_mul, hL2]
              exact hsupp2 (s - 2 ^ (r + 1)) hs_le2 (d - 3 * 2 ^ r) hd_sub
            · simp only [n1, h2, ↓reduceIte]
        · intro t ht d hne
          by_cases hlt : t < 2 ^ (r + 1)
          · exact hstep t hlt d hne
          · have hge : 2 ^ (r + 1) ≤ t := Nat.le_of_not_lt hlt
            by_cases hlast_t : t = 2 ^ (r + 1 + 1) - 1
            · subst hlast_t
              have hadd1 : 2 ^ (r + 1 + 1) - 1 + 1 = 2 ^ (r + 1 + 1) :=
                Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 4) (h2k1 ▸ Nat.mul_le_mul_left 4 h2r))
              have hnxt : r001 (2 ^ (r + 1 + 1) - 1 + 1) d = ((d == 0) || (d == 3 * 2 ^ (r + 1))) := by
                rw [hadd1, ← Nat.add_zero (2 ^ (r + 1 + 1)),
                    r001_block (r + 1 + 1) 0 d (Nat.succ_le_succ (Nat.zero_le _)) (Nat.pow_pos (by decide : 0 < 2))]
                simp only [Nat.add_sub_cancel, r001_zero]
                by_cases h1 : d < 3 * 2 ^ (r + 1)
                · simp only [h1, ↓reduceIte, beq_false_of_ne (Nat.ne_of_lt h1), Bool.or_false]
                · have hge1 : 3 * 2 ^ (r + 1) ≤ d := Nat.le_of_not_lt h1
                  have ne0 : (d == 0) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_trans h3_1 hge1)))
                  by_cases h2 : d < 2 * (3 * 2 ^ (r + 1))
                  · simp only [h1, h2, ↓reduceIte, ne0, Bool.false_or]
                    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
                    exact ⟨fun h => Nat.le_antisymm (Nat.le_of_sub_eq_zero h) hge1, fun h => by rw [h, Nat.sub_self]⟩
                  · have neL : (d == 3 * 2 ^ (r + 1)) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by
                      rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 3) h3_1)) (Nat.le_of_not_lt h2)))
                    simp only [h1, h2, ↓reduceIte, ne0, neL]; rfl
              rw [hnxt]
              exact r001_seam_step (3 * 2 ^ (r + 1)) d h3_1 _ hcur_all hne
            · have hlt_last : t < 2 ^ (r + 1 + 1) - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_of_add_le ht) hlast_t
              have hs_le2 : t - 2 ^ (r + 1) ≤ 2 ^ (r + 1) - 2 := by
                have hle2 : t ≤ 2 ^ (r + 1 + 1) - 2 := by
                  have h2_1 : 2 ^ (r + 1 + 1) - 2 + 1 = 2 ^ (r + 1 + 1) - 1 := by
                    rw [← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 4) (h2k1 ▸ Nat.mul_le_mul_left 4 h2r)),
                        Nat.sub_add_eq (2 ^ (r + 1 + 1) + 1) 1 1, Nat.add_sub_cancel]
                  rw [← h2_1] at hlt_last; exact Nat.le_of_lt_succ hlt_last
                apply Nat.sub_le_of_le_add
                rwa [Nat.add_comm, ← Nat.add_sub_assoc h2_0, ← Nat.two_mul, h2p]
              rw [← Nat.add_sub_of_le hge] at hne ⊢
              exact r001_step_block r (t - 2 ^ (r + 1)) d hs_le2 hsupp2 hstep hne
        · rw [← hL2, ← h2p, Nat.two_mul, sumNat_add]
          have hfirst : sumNat (2 ^ (r + 1)) (fun t => sumNat (2 * (3 * 2 ^ r)) (fun d => (r001 t d).toNat)) =
                        sumNat (2 ^ (r + 1)) (fun t => sumNat (3 * 2 ^ r) (fun d => (r001 t d).toNat)) := by
            apply sumNat_congr; intro t ht
            rw [Nat.two_mul, sumNat_add]
            have hz : sumNat (3 * 2 ^ r) (fun i => (r001 t (3 * 2 ^ r + i)).toNat) = 0 :=
              sumNat_zero (3 * 2 ^ r) _ (fun i _ => by rw [hsupp t ht (3 * 2 ^ r + i) (Nat.le_add_right _ i)]; rfl)
            rw [hz, Nat.add_zero]
          have hsecond : sumNat (2 ^ (r + 1)) (fun s => sumNat (2 * (3 * 2 ^ r)) (fun d => (r001 (2 ^ (r + 1) + s) d).toNat)) =
                         2 * sumNat (2 ^ (r + 1)) (fun s => sumNat (3 * 2 ^ r) (fun d => (r001 s d).toNat)) := by
            have hwt : ∀ s < 2 ^ (r + 1), sumNat (2 * (3 * 2 ^ r)) (fun d => (r001 (2 ^ (r + 1) + s) d).toNat) =
                sumNat (3 * 2 ^ r) (fun d => (r001 s d).toNat) + sumNat (3 * 2 ^ r) (fun d => (r001 s d).toNat) := by
              intro s hs
              rw [Nat.two_mul, sumNat_add]
              have ha : sumNat (3 * 2 ^ r) (fun d => (r001 (2 ^ (r + 1) + s) d).toNat) = sumNat (3 * 2 ^ r) (fun d => (r001 s d).toNat) :=
                sumNat_congr (3 * 2 ^ r) _ _ (fun d hd => by rw [r001_block (r + 1) s d hr1 hs]; simp only [Nat.add_sub_cancel, hd, ↓reduceIte])
              have hb : sumNat (3 * 2 ^ r) (fun i => (r001 (2 ^ (r + 1) + s) (3 * 2 ^ r + i)).toNat) = sumNat (3 * 2 ^ r) (fun i => (r001 s i).toNat) :=
                sumNat_congr (3 * 2 ^ r) _ _ (fun i hi => by
                  rw [r001_block (r + 1) s (3 * 2 ^ r + i) hr1 hs]
                  have hlt2 : 3 * 2 ^ r + i < 2 * (3 * 2 ^ r) := by rw [Nat.two_mul]; exact Nat.add_lt_add_left hi (3 * 2 ^ r)
                  simp only [Nat.add_sub_cancel, Nat.not_lt.mpr (Nat.le_add_right _ i), hlt2, ↓reduceIte, Nat.add_sub_cancel_left])
              rw [ha, hb]
            rw [sumNat_congr _ _ _ hwt, total_add, Nat.two_mul]
          rw [hfirst, hsecond, hsum, Nat.pow_succ, Nat.mul_comm (3 ^ r) 3, ← Nat.mul_assoc 4,
              show 4 * 3 * 3 ^ r = 4 * 3 ^ r + 2 * (4 * 3 ^ r) by
                rw [Nat.mul_assoc 4 3, Nat.mul_left_comm 2 4, ← Nat.mul_add,
                    show 3 * 3 ^ r = 3 ^ r + 2 * 3 ^ r by rw [show (3 : Nat) = 1 + 2 by rfl, Nat.add_mul, Nat.one_mul]]]
  refine ⟨rowToCone row001, rowToCone_isM7 1 row001 (by simp [row001, r001_zero]) ?_, ?_⟩
  · intro t j hj hne
    rw [tripleAt_row001 t j hj (r001_support_cone t)] at hne ⊢
    unfold row001
    have hjle : j ≤ 2 * (t + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_of_lt_succ hj
    simp only [hjle, ↓reduceIte]
    have hlt_pow : t < 2 ^ (t + 1) := Nat.lt_trans (Nat.lt_succ_self t) Nat.lt_two_pow_self
    exact (hmain (t + 1) (Nat.succ_le_succ (Nat.zero_le t))).2.2.2.1 t hlt_pow (2 * t + 2 - j) hne
  · intro k hk
    rw [coneBlacks_rowToCone]
    have hwt : ∀ t < 2 ^ (k + 1),
        rowWeight (2 * t + 1) (row001 t) = sumNat (3 * 2 ^ k) (fun d => (r001 t d).toNat) := by
      intro t ht
      have hrev : rowWeight (2 * t + 1) (row001 t) = sumNat (2 * t + 1) (fun d => (r001 t d).toNat) := by
        unfold rowWeight
        rw [← sumNat_rev (2 * t + 1) (fun d => (r001 t d).toNat)]
        exact sumNat_congr (2 * t + 1) _ _ (fun j hj => by unfold row001; simp only [Nat.le_of_lt_succ hj, Nat.add_sub_cancel, ↓reduceIte])
      rw [hrev]
      by_cases hle : 2 * t + 1 ≤ 3 * 2 ^ k
      · symm
        rw [← Nat.add_sub_of_le hle, sumNat_add]
        have hz : sumNat (3 * 2 ^ k - (2 * t + 1)) (fun i => (r001 t (2 * t + 1 + i)).toNat) = 0 :=
          sumNat_zero _ _ (fun i _ => by rw [r001_support_cone t _ (Nat.le_add_right _ i)]; rfl)
        rw [hz, Nat.add_zero]
      · have hge : 3 * 2 ^ k ≤ 2 * t + 1 := Nat.le_of_lt (Nat.lt_of_not_ge hle)
        rw [← Nat.add_sub_of_le hge, sumNat_add]
        have hz : sumNat (2 * t + 1 - 3 * 2 ^ k) (fun i => (r001 t (3 * 2 ^ k + i)).toNat) = 0 :=
          sumNat_zero _ _ (fun i _ => by
            have hsup := (hmain (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).1 t ht (3 * 2 ^ k + i)
            simp only [Nat.add_sub_cancel] at hsup
            rw [hsup (Nat.le_add_right _ i)]; rfl)
        rw [hz, Nat.add_zero]
    rw [sumNat_congr _ _ _ hwt]
    have hres := (hmain (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2.2.2.2
    simpa only [Nat.add_sub_cancel] using hres

private def base000 : Nat → Nat
  | 0 => 1
  | 1 => 7
  | 2 => 19
  | 3 => 123
  | 4 => 275
  | _ => 0

private def row000 (t : Nat) : Nat → Bool :=
  if ht : t ≤ 4 then fun j => (base000 t).testBit j
  else
    let m := Nat.log2 (t - 1)
    let p := 2 ^ m
    let s := t - p
    have hlt1 : 2 + s < t := by
      have hp : p ≤ t - 1 := (Nat.le_log2 (by omega)).mp (Nat.le_refl m)
      have hp4 : 4 ≤ p := by
        have hm2 : 2 ≤ m := (Nat.le_log2 (by omega)).mpr (show 2 ^ 2 ≤ t - 1 by omega)
        exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hm2)
      omega
    have hlt2 : s < t := by omega
    have hlt3 : t - 1 < t := by omega
    if t ≤ 2 * p - 3 then
      concatRow (2 * (2 + s) + 1) (2 * p - 5 - 2 * s) (row000 (2 + s)) (row000 s)
    else if t = 2 * p - 2 then
      stepECA 30 (2 * (t - 1) + 1) (row000 (t - 1))
    else if t = 2 * p - 1 then
      fun j => j != 2
    else
      fun j => (j == 0) || (j == 1) || (j == 4) || (j == 4 * p)
termination_by t

private theorem row000_le4 (t j : Nat) (ht : t ≤ 4) : row000 t j = (base000 t).testBit j := by
  rw [row000]; simp [ht]

private theorem row000_0 (j : Nat) : row000 0 j = (1 : Nat).testBit j := row000_le4 0 j (by decide)
private theorem row000_1 (j : Nat) : row000 1 j = (7 : Nat).testBit j := row000_le4 1 j (by decide)
private theorem row000_2 (j : Nat) : row000 2 j = (19 : Nat).testBit j := row000_le4 2 j (by decide)
private theorem row000_3 (j : Nat) : row000 3 j = (123 : Nat).testBit j := row000_le4 3 j (by decide)
private theorem row000_4 (j : Nat) : row000 4 j = (275 : Nat).testBit j := row000_le4 4 j (by decide)

private theorem pow2_ge4 (m : Nat) (hm : 2 ≤ m) : 4 ≤ 2 ^ m :=
  Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hm)

private theorem pow2_succ_eq (m : Nat) : 2 ^ (m + 1) = 2 * 2 ^ m := by
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem pow2_add2_eq (m : Nat) : 2 ^ (m + 2) = 4 * 2 ^ m := by
  rw [pow2_succ_eq, pow2_succ_eq, ← Nat.mul_assoc]

private theorem row000_concat (m s j : Nat) (hm : 2 ≤ m) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ m - 3) :
    row000 (2 ^ m + s) j = concatRow (2 * (2 + s) + 1) (2 ^ (m + 1) - 5 - 2 * s) (row000 (2 + s)) (row000 s) j := by
  have h4 : 4 ≤ 2 ^ m := pow2_ge4 m hm
  have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow2_succ_eq m
  have hnot4 : ¬ (2 ^ m + s ≤ 4) := Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 4 < 4 + 1) (Nat.add_le_add h4 hs1))
  have hle3 : 2 ^ m + s ≤ 2 * 2 ^ m - 3 := by
    rw [Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 3 ≤ 4) h4)]
    exact Nat.add_le_add_left hs2 _
  have hsub1 : 2 ^ m + s - 1 = 2 ^ m + (s - 1) := Nat.add_sub_assoc hs1 (2 ^ m)
  have hs1_lt : s - 1 < 2 ^ m := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le s 1) hs2) (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 4) h4) (by decide : 0 < 3))
  have hlog : Nat.log2 (2 ^ m + s - 1) = m := by rw [hsub1]; exact log2_pow2_add m (s - 1) hs1_lt
  rw [row000]
  simp only [hnot4, ↓reduceDIte, hlog, hle3, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [h2m1]

private theorem row000_m2 (m j : Nat) (hm : 2 ≤ m) :
    row000 (2 ^ (m + 1) - 2) j = stepECA 30 (2 * (2 ^ (m + 1) - 3) + 1) (row000 (2 ^ (m + 1) - 3)) j := by
  have h4 : 4 ≤ 2 ^ m := pow2_ge4 m hm
  have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow2_succ_eq m
  have h8 : 8 ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 h4
  have hnot4 : ¬ (2 * 2 ^ m - 2 ≤ 4) := Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 4 < 8 - 2) (Nat.sub_le_sub_right h8 2))
  have hsub3 : 2 * 2 ^ m - 2 - 1 = 2 * 2 ^ m - 3 := Nat.sub_sub (2 * 2 ^ m) 2 1
  have h3_eq : 2 * 2 ^ m - 3 = 2 ^ m + (2 ^ m - 3) := by rw [Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 3 ≤ 4) h4)]
  have hlt3 : 2 ^ m - 3 < 2 ^ m := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 4) h4) (by decide : 0 < 3)
  have hlog : Nat.log2 (2 * 2 ^ m - 3) = m := by rw [h3_eq]; exact log2_pow2_add m (2 ^ m - 3) hlt3
  have hnot3 : ¬ (2 * 2 ^ m - 2 ≤ 2 * 2 ^ m - 3) := Nat.not_le.mpr (by
    have : 2 * 2 ^ m - 3 + 1 = 2 * 2 ^ m - 2 := by
      rw [← Nat.sub_add_comm (Nat.le_trans (by decide : 3 ≤ 8) h8), Nat.sub_add_eq (2 * 2 ^ m + 1) 1 2, Nat.add_sub_cancel]
    rw [← this]; exact Nat.lt_succ_self _)
  rw [h2m1, row000]
  simp only [hnot4, ↓reduceDIte, hsub3, hlog, hnot3, ↓reduceIte]

private theorem row000_m1 (m j : Nat) (hm : 2 ≤ m) :
    row000 (2 ^ (m + 1) - 1) j = (j != 2) := by
  have h4 : 4 ≤ 2 ^ m := pow2_ge4 m hm
  have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow2_succ_eq m
  have h8 : 8 ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 h4
  have hnot4 : ¬ (2 * 2 ^ m - 1 ≤ 4) := Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 4 < 8 - 1) (Nat.sub_le_sub_right h8 1))
  have hsub2 : 2 * 2 ^ m - 1 - 1 = 2 ^ m + (2 ^ m - 2) := by
    rw [Nat.sub_sub, Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 2 ≤ 4) h4)]
  have hlt2 : 2 ^ m - 2 < 2 ^ m := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 4) h4) (by decide : 0 < 2)
  have hlog : Nat.log2 (2 * 2 ^ m - 1 - 1) = m := by rw [hsub2]; exact log2_pow2_add m (2 ^ m - 2) hlt2
  have hlt_2_1 : 2 * 2 ^ m - 2 < 2 * 2 ^ m - 1 := by
    have : 2 * 2 ^ m - 2 + 1 = 2 * 2 ^ m - 1 := by
      rw [← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 8) h8), Nat.sub_add_eq (2 * 2 ^ m + 1) 1 1, Nat.add_sub_cancel]
    rw [← this]; exact Nat.lt_succ_self _
  have hnot3 : ¬ (2 * 2 ^ m - 1 ≤ 2 * 2 ^ m - 3) :=
    Nat.not_le.mpr (Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (by decide : 2 ≤ 3) _) hlt_2_1)
  have hne2 : ¬ (2 * 2 ^ m - 1 = 2 * 2 ^ m - 2) := Nat.ne_of_gt hlt_2_1
  rw [h2m1, row000]
  simp only [hnot4, ↓reduceDIte, hlog, hnot3, hne2, ↓reduceIte]

private theorem row000_m0 (m j : Nat) (hm : 2 ≤ m) :
    row000 (2 ^ (m + 1)) j = ((j == 0) || (j == 1) || (j == 4) || (j == 2 ^ (m + 2))) := by
  have h4 : 4 ≤ 2 ^ m := pow2_ge4 m hm
  have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow2_succ_eq m
  have h2m2 : 2 ^ (m + 2) = 4 * 2 ^ m := pow2_add2_eq m
  have h8 : 8 ≤ 2 ^ (m + 1) := by rw [h2m1]; exact Nat.mul_le_mul_left 2 h4
  have hnot4 : ¬ (2 ^ (m + 1) ≤ 4) := Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 4 < 8) h8)
  have hsub1 : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by
    rw [h2m1, Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 1 ≤ 4) h4)]
  have hlt1 : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 4) h4) (by decide : 0 < 1)
  have hlog : Nat.log2 (2 ^ (m + 1) - 1) = m := by rw [hsub1]; exact log2_pow2_add m (2 ^ m - 1) hlt1
  have hpos : 0 < 2 * 2 ^ m := Nat.lt_of_lt_of_le (by decide : 0 < 8) (h2m1 ▸ h8)
  have hlt_1 : 2 * 2 ^ m - 1 < 2 ^ (m + 1) := by rw [h2m1]; exact Nat.sub_lt hpos (by decide : 0 < 1)
  have hnot3 : ¬ (2 ^ (m + 1) ≤ 2 * 2 ^ m - 3) :=
    Nat.not_le.mpr (Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (by decide : 1 ≤ 3) _) hlt_1)
  have hne2 : ¬ (2 ^ (m + 1) = 2 * 2 ^ m - 2) :=
    Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (by decide : 1 ≤ 2) _) hlt_1)
  have hne1 : ¬ (2 ^ (m + 1) = 2 * 2 ^ m - 1) := Nat.ne_of_gt hlt_1
  rw [row000]
  simp only [hnot4, ↓reduceDIte, hlog, hnot3, hne2, hne1, ↓reduceIte, h2m2]

private theorem step30_ne2_full (N j : Nat) (hN : 8 ≤ N) (hj : j < N + 1) :
    ecaBit 30 (tripleAt (N - 1) (fun i => i != 2) j) = ((j == 0) || (j == 1) || (j == 4) || (j == N)) := by
  unfold tripleAt rowAt
  have h7 : 7 ≤ N - 1 := Nat.le_sub_of_add_le hN
  have p0 : 0 < N - 1 := Nat.lt_of_lt_of_le (by decide : 0 < 7) h7
  have p1 : 1 < N - 1 := Nat.lt_of_lt_of_le (by decide : 1 < 7) h7
  have p2 : 2 < N - 1 := Nat.lt_of_lt_of_le (by decide : 2 < 7) h7
  have p3 : 3 < N - 1 := Nat.lt_of_lt_of_le (by decide : 3 < 7) h7
  have p4 : 4 < N - 1 := Nat.lt_of_lt_of_le (by decide : 4 < 7) h7
  have n2 : (2 : Nat) ≠ N := Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 8) hN)
  have n3 : (3 : Nat) ≠ N := Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 3 < 8) hN)
  match j with
  | 0 => simp only [Nat.not_le.mpr (by decide : 0 < 2), Nat.not_le.mpr (by decide : 0 < 1), p0, ↓reduceIte]; rfl
  | 1 => simp only [Nat.not_le.mpr (by decide : 1 < 2), Nat.le_refl 1, p0, p1, ↓reduceIte]; rfl
  | 2 => simp only [Nat.le_refl 2, show 1 ≤ 2 by decide, p0, p1, p2, ↓reduceIte, beq_false_of_ne n2]; rfl
  | 3 => simp only [show 2 ≤ 3 by decide, show 1 ≤ 3 by decide, p1, p2, p3, ↓reduceIte, beq_false_of_ne n3]; rfl
  | 4 => simp only [show 2 ≤ 4 by decide, show 1 ≤ 4 by decide, p2, p3, p4, ↓reduceIte]; rfl
  | k + 5 =>
    have h2le : 2 ≤ k + 5 := Nat.le_add_left 2 (k + 3)
    have h1le : 1 ≤ k + 5 := Nat.le_add_left 1 (k + 4)
    have hne0 : (k + 5 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
    have hne1 : (k + 5 == 1) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_add_left 5 k)))
    have hne4 : (k + 5 == 4) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 4 < 5) (Nat.le_add_left 5 k)))
    have h2ne2 : (k + 5 - 2 != 2) = true := bne_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 k)))
    have h1ne2 : (k + 5 - 1 != 2) = true := bne_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 4) (Nat.le_add_left 4 k)))
    have h0ne2 : (k + 5 != 2) = true := bne_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 5) (Nat.le_add_left 5 k)))
    have hleN : k + 5 ≤ N := Nat.le_of_lt_succ hj
    by_cases hjend : k + 5 = N
    · rw [hjend]
      have h2N : 2 ≤ N := Nat.le_trans (by decide : 2 ≤ 8) hN
      have h1N : 1 ≤ N := Nat.le_trans (by decide : 1 ≤ 8) hN
      have hlt2 : N - 2 < N - 1 := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (by decide : 1 < 8) hN) (by decide : 1 < 2)
      have n1 : ¬ N - 1 < N - 1 := Nat.lt_irrefl _
      have n0 : ¬ N < N - 1 := Nat.not_lt.mpr (Nat.sub_le N 1)
      have hN2ne2 : (N - 2 != 2) = true := bne_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 8 - 2) (Nat.sub_le_sub_right hN 2)))
      simp only [h2N, h1N, hlt2, n1, n0, ↓reduceIte, hN2ne2, beq_self_eq_true, Bool.or_true]; rfl
    · have hltN : k + 5 < N := Nat.lt_of_le_of_ne hleN hjend
      have hleN1 : k + 5 ≤ N - 1 := Nat.le_sub_of_add_le hltN
      by_cases hjend1 : k + 5 = N - 1
      · have hlt2 : k + 5 - 2 < N - 1 := by rw [hjend1]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7) (by decide : 0 < 2)
        have hlt1 : k + 5 - 1 < N - 1 := by rw [hjend1]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7) (by decide : 0 < 1)
        have n0 : ¬ k + 5 < N - 1 := by rw [hjend1]; exact Nat.lt_irrefl _
        simp only [h2le, h1le, hlt2, hlt1, n0, ↓reduceIte, h2ne2, h1ne2, hne0, hne1, hne4, beq_false_of_ne hjend]; rfl
      · have hlt0 : k + 5 < N - 1 := Nat.lt_of_le_of_ne hleN1 hjend1
        have hlt2 : k + 5 - 2 < N - 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ 2) hlt0
        have hlt1 : k + 5 - 1 < N - 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt0
        simp only [h2le, h1le, hlt2, hlt1, hlt0, ↓reduceIte, h2ne2, h1ne2, h0ne2, hne0, hne1, hne4, beq_false_of_ne hjend]; rfl

private theorem step30_ne2_left (W N j : Nat) (hN : 8 ≤ N) (hW : N + 1 ≤ W) (hj : j < N)
    (f : Nat → Bool) (hf1 : ∀ i < N - 1, f i = (i != 2)) (hf2 : f (N - 1) = false) :
    ecaBit 30 (tripleAt W f j) = ((j == 0) || (j == 1) || (j == 4)) := by
  unfold tripleAt rowAt
  have h7 : 7 ≤ N - 1 := Nat.le_sub_of_add_le hN
  have hNW : N ≤ W := Nat.le_trans (Nat.le_succ N) hW
  have hN1W : N - 1 < W := Nat.lt_of_le_of_lt (Nat.sub_le N 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hW)
  have p0 : 0 < W := Nat.lt_of_lt_of_le (by decide : 0 < 8) (Nat.le_trans hN hNW)
  have p1 : 1 < W := Nat.lt_of_lt_of_le (by decide : 1 < 8) (Nat.le_trans hN hNW)
  have p2 : 2 < W := Nat.lt_of_lt_of_le (by decide : 2 < 8) (Nat.le_trans hN hNW)
  have p3 : 3 < W := Nat.lt_of_lt_of_le (by decide : 3 < 8) (Nat.le_trans hN hNW)
  have p4 : 4 < W := Nat.lt_of_lt_of_le (by decide : 4 < 8) (Nat.le_trans hN hNW)
  match j with
  | 0 => simp only [Nat.not_le.mpr (by decide : 0 < 2), Nat.not_le.mpr (by decide : 0 < 1), p0, ↓reduceIte, hf1 0 (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7)]; rfl
  | 1 => simp only [Nat.not_le.mpr (by decide : 1 < 2), Nat.le_refl 1, p0, p1, ↓reduceIte, hf1 0 (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7), hf1 1 (Nat.lt_of_lt_of_le (by decide : 1 < 7) h7)]; rfl
  | 2 => simp only [Nat.le_refl 2, show 1 ≤ 2 by decide, p0, p1, p2, ↓reduceIte, hf1 0 (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7), hf1 1 (Nat.lt_of_lt_of_le (by decide : 1 < 7) h7), hf1 2 (Nat.lt_of_lt_of_le (by decide : 2 < 7) h7)]; rfl
  | 3 => simp only [show 2 ≤ 3 by decide, show 1 ≤ 3 by decide, p1, p2, p3, ↓reduceIte, hf1 1 (Nat.lt_of_lt_of_le (by decide : 1 < 7) h7), hf1 2 (Nat.lt_of_lt_of_le (by decide : 2 < 7) h7), hf1 3 (Nat.lt_of_lt_of_le (by decide : 3 < 7) h7)]; rfl
  | 4 => simp only [show 2 ≤ 4 by decide, show 1 ≤ 4 by decide, p2, p3, p4, ↓reduceIte, hf1 2 (Nat.lt_of_lt_of_le (by decide : 2 < 7) h7), hf1 3 (Nat.lt_of_lt_of_le (by decide : 3 < 7) h7), hf1 4 (Nat.lt_of_lt_of_le (by decide : 4 < 7) h7)]; rfl
  | k + 5 =>
    have h2le : 2 ≤ k + 5 := Nat.le_add_left 2 (k + 3)
    have h1le : 1 ≤ k + 5 := Nat.le_add_left 1 (k + 4)
    have hne0 : (k + 5 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
    have hne1 : (k + 5 == 1) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_add_left 5 k)))
    have hne4 : (k + 5 == 4) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 4 < 5) (Nat.le_add_left 5 k)))
    have h2ne2 : (k + 5 - 2 != 2) = true := bne_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 k)))
    have h1ne2 : (k + 5 - 1 != 2) = true := bne_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 4) (Nat.le_add_left 4 k)))
    have h0ne2 : (k + 5 != 2) = true := bne_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 5) (Nat.le_add_left 5 k)))
    have q0 : k + 5 < W := Nat.lt_of_lt_of_le hj hNW
    have q1 : k + 5 - 1 < W := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) q0
    have q2 : k + 5 - 2 < W := Nat.lt_of_le_of_lt (Nat.sub_le _ 2) q0
    have hleN1 : k + 5 ≤ N - 1 := Nat.le_sub_of_add_le hj
    by_cases hjend : k + 5 = N - 1
    · have lt2 : k + 5 - 2 < N - 1 := by rw [hjend]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7) (by decide : 0 < 2)
      have lt1 : k + 5 - 1 < N - 1 := by rw [hjend]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7) (by decide : 0 < 1)
      simp only [h2le, h1le, q2, q1, q0, ↓reduceIte, hf1 _ lt2, hf1 _ lt1, hjend ▸ hf2, h2ne2, h1ne2, hne0, hne1, hne4]; rfl
    · have lt0 : k + 5 < N - 1 := Nat.lt_of_le_of_ne hleN1 hjend
      have lt2 : k + 5 - 2 < N - 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ 2) lt0
      have lt1 : k + 5 - 1 < N - 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) lt0
      simp only [h2le, h1le, q2, q1, q0, ↓reduceIte, hf1 _ lt2, hf1 _ lt1, hf1 _ lt0, h2ne2, h1ne2, h0ne2, hne0, hne1, hne4]; rfl

private def IsolatedAfter4 (w : Nat) (r : Nat → Bool) : Prop :=
  (0 < w → r 0 = true) ∧ (1 < w → r 1 = true) ∧ (2 < w → r 2 = false) ∧ (3 < w → r 3 = false) ∧ (4 < w → r 4 = true) ∧
  ∀ j, 4 ≤ j → j < w → r j = true → (j + 1 < w → r (j + 1) = false) ∧ (j + 2 < w → r (j + 2) = false)

private theorem step31_of_isolated (w : Nat) (r : Nat → Bool) (hw : 5 ≤ w) (hiso : IsolatedAfter4 w r) :
    ∀ j < w + 2, stepECA 31 w r j = (j != 2) := by
  obtain ⟨h0, h1, h2, h3, h4, hgap⟩ := hiso
  have p0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 5) hw
  have p1 : 1 < w := Nat.lt_of_lt_of_le (by decide : 1 < 5) hw
  have p2 : 2 < w := Nat.lt_of_lt_of_le (by decide : 2 < 5) hw
  have p3 : 3 < w := Nat.lt_of_lt_of_le (by decide : 3 < 5) hw
  have p4 : 4 < w := Nat.lt_of_lt_of_le (by decide : 4 < 5) hw
  intro j _
  unfold stepECA tripleAt rowAt
  match j with
  | 0 => simp only [Nat.not_le.mpr (by decide : 0 < 2), Nat.not_le.mpr (by decide : 0 < 1), p0, ↓reduceIte, h0 p0]; rfl
  | 1 => simp only [Nat.not_le.mpr (by decide : 1 < 2), Nat.le_refl 1, p0, p1, ↓reduceIte, h0 p0, h1 p1]; rfl
  | 2 => simp only [Nat.le_refl 2, show 1 ≤ 2 by decide, p0, p1, p2, ↓reduceIte, h0 p0, h1 p1, h2 p2]; rfl
  | 3 => simp only [show 2 ≤ 3 by decide, show 1 ≤ 3 by decide, p1, p2, p3, ↓reduceIte, h1 p1, h2 p2, h3 p3]; rfl
  | 4 => simp only [show 2 ≤ 4 by decide, show 1 ≤ 4 by decide, p2, p3, p4, ↓reduceIte, h2 p2, h3 p3, h4 p4]; rfl
  | 5 =>
    have h5 : (if 5 < w then r 5 else false) = false := by
      by_cases hlt : 5 < w
      · simp only [hlt, ↓reduceIte]; exact (hgap 4 (Nat.le_refl 4) p4 (h4 p4)).1 hlt
      · simp only [hlt, ↓reduceIte]
    simp only [show 2 ≤ 5 by decide, show 1 ≤ 5 by decide, p3, p4, ↓reduceIte, h3 p3, h4 p4, h5]; rfl
  | k + 6 =>
    have h2le : 2 ≤ k + 6 := Nat.le_add_left 2 (k + 4)
    have h1le : 1 ≤ k + 6 := Nat.le_add_left 1 (k + 5)
    have hjne2 : (k + 6 != 2) = true := bne_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 6) (Nat.le_add_left 6 k)))
    have hsub2 : k + 6 - 2 = k + 4 := rfl
    have hsub1 : k + 6 - 1 = k + 5 := rfl
    simp only [h2le, h1le, hsub2, hsub1, ↓reduceIte, hjne2]
    have hab : (if k + 4 < w then r (k + 4) else false) = true →
        (if k + 5 < w then r (k + 5) else false) = false ∧ (if k + 6 < w then r (k + 6) else false) = false := by
      intro ha
      by_cases hlt2 : k + 4 < w
      · simp only [hlt2, ↓reduceIte] at ha
        have hg := hgap (k + 4) (Nat.le_add_left 4 k) hlt2 ha
        constructor
        · by_cases hlt1 : k + 5 < w
          · simp only [hlt1, ↓reduceIte]; exact hg.1 hlt1
          · simp only [hlt1, ↓reduceIte]
        · by_cases hlt0 : k + 6 < w
          · simp only [hlt0, ↓reduceIte]; exact hg.2 hlt0
          · simp only [hlt0, ↓reduceIte]
      · simp only [hlt2, ↓reduceIte] at ha; exact Bool.noConfusion ha
    have hbc : (if k + 5 < w then r (k + 5) else false) = true →
        (if k + 6 < w then r (k + 6) else false) = false := by
      intro hb
      by_cases hlt1 : k + 5 < w
      · simp only [hlt1, ↓reduceIte] at hb
        have hg := hgap (k + 5) (Nat.le_trans (by decide : 4 ≤ 5) (Nat.le_add_left 5 k)) hlt1 hb
        by_cases hlt0 : k + 6 < w
        · simp only [hlt0, ↓reduceIte]; exact hg.1 hlt0
        · simp only [hlt0, ↓reduceIte]
      · simp only [hlt1, ↓reduceIte] at hb; exact Bool.noConfusion hb
    cases ha : (if k + 4 < w then r (k + 4) else false)
    · cases hb : (if k + 5 < w then r (k + 5) else false)
      · cases hc : (if k + 6 < w then r (k + 6) else false) <;> rfl
      · rw [hbc hb]; rfl
    · obtain ⟨hb, hc⟩ := hab ha; rw [hb, hc]; rfl

private def Inv000 (m : Nat) : Prop :=
  IsolatedAfter4 (2 ^ (m + 1) - 3) (row000 (2 ^ m - 2)) ∧
  (∀ j < 2 ^ (m + 1) - 1, row000 (2 ^ m - 1) j = (j != 2)) ∧
  (∀ j < 2 ^ (m + 1) + 1, row000 (2 ^ m) j = ((j == 0) || (j == 1) || (j == 4) || (j == 2 ^ (m + 1)))) ∧
  (row000 (2 ^ m - 3) 0 = true ∧ row000 (2 ^ m - 3) 1 = true) ∧
  (∀ t < 2 ^ m, ValidStep 0 (2 * t + 1) (row000 t) (row000 (t + 1))) ∧
  (rowWeight (2 ^ (m + 1) - 3) (row000 (2 ^ m - 2)) = 2 * m - 1) ∧
  sumNat (2 ^ m) (fun t => rowWeight (2 * t + 1) (row000 t)) = 20 * 3 ^ (m - 2) - 2 ^ (m + 1) + 1

private theorem inv000_base : Inv000 2 := by
  have hchk_val : allBelow 4 (fun t => checkValidStep 0 (2 * t + 1) (fun j => (base000 t).testBit j) (fun j => (base000 (t + 1)).testBit j)) = true := by
    decide +kernel
  have hchk3 : allBelow 7 (fun j => (base000 3).testBit j == (j != 2)) = true := by decide +kernel
  have hchk4 : allBelow 9 (fun j => (base000 4).testBit j == ((j == 0) || (j == 1) || (j == 4) || (j == 8))) = true := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => by rw [row000_2]; rfl,
            fun _ => by rw [row000_2]; rfl,
            fun _ => by rw [row000_2]; rfl,
            fun _ => by rw [row000_2]; rfl,
            fun _ => by rw [row000_2]; rfl,
            fun j h4 hlt _ => ?_⟩
    have hj4 : j = 4 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) h4
    subst hj4; exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (Nat.not_lt.mpr (by decide : 5 ≤ 6))⟩
  · intro j hj
    rw [row000_3]
    exact beq_iff_eq.mp (Rule30StripCertificates.allBelow_spec hchk3 j hj)
  · intro j hj
    rw [row000_4]
    exact beq_iff_eq.mp (Rule30StripCertificates.allBelow_spec hchk4 j hj)
  · exact ⟨by rw [row000_1]; rfl, by rw [row000_1]; rfl⟩
  · intro t ht
    have hv := validStep_of_check 0 (2 * t + 1) _ _ (Rule30StripCertificates.allBelow_spec hchk_val t ht)
    exact validStep_congr 0 (2 * t + 1) _ _ _ _
      (fun j _ => (row000_le4 t j (Nat.le_of_lt ht)).symm)
      (fun j _ => (row000_le4 (t + 1) j ht).symm) hv
  · change sumNat 5 (fun j => (row000 2 j).toNat) = 3
    simp only [sumNat, row000_2]; rfl
  · change sumNat 4 (fun t => rowWeight (2 * t + 1) (row000 t)) = 13
    simp only [sumNat, rowWeight, row000_0, row000_1, row000_2, row000_3]; rfl

private theorem row000_wt_m1 (k : Nat) (hk : 2 ≤ k) :
    rowWeight (2 ^ (k + 1) - 1) (row000 (2 ^ k - 1)) = 2 ^ (k + 1) - 2 := by
  have h4 : 4 ≤ 2 ^ k := pow2_ge4 k hk
  have h8 : 8 ≤ 2 ^ (k + 1) := by rw [pow2_succ_eq]; exact Nat.mul_le_mul_left 2 h4
  have heq : ∀ j < 2 ^ (k + 1) - 1, row000 (2 ^ k - 1) j = (j != 2) := by
    intro j hj
    cases k with
    | zero => exact absurd hk (Nat.not_le.mpr (by decide))
    | succ r' =>
      cases r' with
      | zero => exact absurd hk (Nat.not_le.mpr (by decide))
      | succ k' =>
        cases k' with
        | zero =>
          have hchk3 : allBelow 7 (fun j => (base000 3).testBit j == (j != 2)) = true := by decide +kernel
          rw [row000_3]; exact beq_iff_eq.mp (Rule30StripCertificates.allBelow_spec hchk3 j hj)
        | succ d' => exact row000_m1 (d' + 2) j (Nat.le_add_left 2 d')
  unfold rowWeight
  rw [sumNat_congr _ _ _ (fun j hj => by rw [heq j hj])]
  have hsp : 2 ^ (k + 1) - 1 = 3 + (2 ^ (k + 1) - 4) := by
    have h4le : 4 ≤ 2 ^ (k + 1) := Nat.le_trans (by decide : 4 ≤ 8) h8
    symm; apply Nat.eq_sub_of_add_eq
    rw [Nat.add_assoc, Nat.add_comm (2 ^ (k + 1) - 4) 1, ← Nat.add_assoc, show 3 + 1 = 4 by rfl, Nat.add_sub_of_le h4le]
  rw [hsp, sumNat_add]
  have h3 : sumNat 3 (fun j => (j != 2).toNat) = 2 := rfl
  have hrest : sumNat (2 ^ (k + 1) - 4) (fun i => (3 + i != 2).toNat) = 2 ^ (k + 1) - 4 := by
    rw [sumNat_congr (2 ^ (k + 1) - 4) _ (fun _ => 1) (fun i _ => by
          rw [bne_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_right 3 i)))]; rfl),
        sumNat_const, Nat.mul_one]
  rw [h3, hrest]
  have h4le : 4 ≤ 2 ^ (k + 1) := Nat.le_trans (by decide : 4 ≤ 8) h8
  apply Nat.eq_sub_of_add_eq
  rw [Nat.add_assoc, Nat.add_comm (2 ^ (k + 1) - 4) 2, ← Nat.add_assoc, show 2 + 2 = 4 by rfl, Nat.add_sub_of_le h4le]

private theorem step30_m2_glue (N j : Nat) (hN : 8 ≤ N) (hj : j < 2 * N - 3)
    (r : Nat → Bool) (hr0 : r 0 = true) :
    ecaBit 30 (tripleAt (2 * N - 5)
      (fun i => if i < N - 1 then (i != 2) else if i = N - 1 then false else r (i - N)) j) =
      if j < N then (j == 0) || (j == 1) || (j == 4)
      else if j = N then false
      else stepECA 30 (N - 5) r (j - N) := by
  let f : Nat → Bool := fun i =>
    if i < N - 1 then (i != 2) else if i = N - 1 then false else r (i - N)
  change ecaBit 30 (tripleAt (2 * N - 5) f j) = _
  have hN1 : N + 1 ≤ 2 * N - 5 := by
    rw [Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 5 ≤ 8) hN)]
    exact Nat.add_le_add_left (Nat.le_sub_of_add_le (Nat.le_trans (by decide : 1 + 5 ≤ 8) hN)) N
  by_cases hjL : j < N
  · simp only [hjL, ↓reduceIte]
    exact step30_ne2_left (2 * N - 5) N j hN hN1 hjL f
      (fun i hi => by simp only [f, hi, ↓reduceIte])
      (by simp only [f, Nat.lt_irrefl, ↓reduceIte])
  · have hgeN : N ≤ j := Nat.le_of_not_lt hjL
    have h2N : 2 ≤ N := Nat.le_trans (by decide : 2 ≤ 8) hN
    have h1N : 1 ≤ N := Nat.le_trans (by decide : 1 ≤ 8) hN
    by_cases hje : j = N
    · subst j
      have q0 : N < 2 * N - 5 := Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hN1
      have q1 : N - 1 < 2 * N - 5 := Nat.lt_of_le_of_lt (Nat.sub_le N 1) q0
      have q2 : N - 2 < 2 * N - 5 := Nat.lt_of_le_of_lt (Nat.sub_le N 2) q0
      have a2 : N - 2 < N - 1 := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (by decide : 1 < 8) hN) (by decide : 1 < 2)
      have ne2 : N - 2 ≠ 2 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 8 - 2) (Nat.sub_le_sub_right hN 2))
      have nN : ¬ N < N - 1 := Nat.not_lt.mpr (Nat.sub_le N 1)
      have nN1 : N ≠ N - 1 := Nat.ne_of_gt (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 8) hN) (by decide : 0 < 1))
      have hf_2 : f (N - 2) = true := by simp only [f, a2, ↓reduceIte, bne_iff_ne]; exact ne2
      have hf_1 : f (N - 1) = false := by simp only [f, Nat.lt_irrefl, ↓reduceIte]
      have hf_0 : f N = true := by simp only [f, nN, nN1, ↓reduceIte, Nat.sub_self, hr0]
      simp only [hjL, ↓reduceIte, tripleAt, rowAt, h2N, h1N, q2, q1, q0, hf_2, hf_1, hf_0]; rfl
    · have hgtN : N < j := Nat.lt_of_le_of_ne hgeN (Ne.symm hje)
      have h2j : 2 ≤ j := Nat.le_trans h2N hgeN
      have h1j : 1 ≤ j := Nat.le_trans h1N hgeN
      have hu1 : 1 ≤ j - N := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hgtN)
      have h2N5 : 2 * N - 5 = N + (N - 5) := by rw [Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 5 ≤ 8) hN)]
      simp only [hjL, hje, ↓reduceIte]
      unfold stepECA; congr 1
      unfold tripleAt rowAt
      simp only [h2j, h1j, hu1, ↓reduceIte]
      congr 1
      · by_cases hu2 : 2 ≤ j - N
        · have hge2 : N ≤ j - 2 := by
            have := Nat.add_le_add_left hu2 N; rw [Nat.add_sub_of_le hgeN] at this; exact Nat.le_sub_of_add_le this
          have n1 : ¬ j - 2 < N - 1 := Nat.not_lt.mpr (Nat.le_trans (Nat.sub_le N 1) hge2)
          have n2 : j - 2 ≠ N - 1 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 8) hN) (by decide : 0 < 1)) hge2)
          have hsub : j - 2 - N = j - N - 2 := Nat.sub_right_comm j 2 N
          have e2 : f (j - 2) = r (j - N - 2) := by simp only [f, n1, n2, ↓reduceIte, hsub]
          by_cases hlt : j - N - 2 < N - 5
          · have hlt' : j - 2 < 2 * N - 5 := by
              rw [h2N5]; have := Nat.add_lt_add_left hlt N; rwa [← hsub, Nat.add_sub_of_le hge2] at this
            simp only [hu2, hlt, hlt', ↓reduceIte, e2]
          · have nlt' : ¬ j - 2 < 2 * N - 5 := fun h => hlt (by
              rw [← hsub]; exact Nat.sub_lt_left_of_lt_add hge2 (by rwa [← h2N5]))
            simp only [hu2, hlt, nlt', ↓reduceIte]
        · have hlt2 : j - N < 2 := Nat.lt_of_not_ge hu2
          have hu_eq : j - N = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt2) hu1
          have hj_eq : j = N + 1 := by rw [← hu_eq, Nat.add_sub_of_le hgeN]
          have eq1 : j - 2 = N - 1 := by rw [hj_eq, Nat.sub_add_eq (N + 1) 1 1, Nat.add_sub_cancel]
          have lt1 : N - 1 < 2 * N - 5 := Nat.lt_of_le_of_lt (Nat.sub_le N 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hN1)
          simp only [hu2, eq1, lt1, ↓reduceIte, f, Nat.lt_irrefl]
      · have hge1 : N ≤ j - 1 := Nat.le_sub_of_add_le hgtN
        have n1 : ¬ j - 1 < N - 1 := Nat.not_lt.mpr (Nat.le_trans (Nat.sub_le N 1) hge1)
        have n2 : j - 1 ≠ N - 1 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 8) hN) (by decide : 0 < 1)) hge1)
        have hsub : j - 1 - N = j - N - 1 := Nat.sub_right_comm j 1 N
        have e1 : f (j - 1) = r (j - N - 1) := by simp only [f, n1, n2, ↓reduceIte, hsub]
        by_cases hlt : j - N - 1 < N - 5
        · have hlt' : j - 1 < 2 * N - 5 := by
            rw [h2N5]; have := Nat.add_lt_add_left hlt N; rwa [← hsub, Nat.add_sub_of_le hge1] at this
          simp only [hlt, hlt', ↓reduceIte, e1]
        · have nlt' : ¬ j - 1 < 2 * N - 5 := fun h => hlt (by
            rw [← hsub]; exact Nat.sub_lt_left_of_lt_add hge1 (by rwa [← h2N5]))
          simp only [hlt, nlt', ↓reduceIte]
      · have n1 : ¬ j < N - 1 := Nat.not_lt.mpr (Nat.le_trans (Nat.sub_le N 1) hgeN)
        have n2 : j ≠ N - 1 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 8) hN) (by decide : 0 < 1)) hgeN)
        have e0 : f j = r (j - N) := by simp only [f, n1, n2, ↓reduceIte]
        by_cases hlt : j - N < N - 5
        · have hlt' : j < 2 * N - 5 := by
            rw [h2N5]; have := Nat.add_lt_add_left hlt N; rwa [Nat.add_sub_of_le hgeN] at this
          simp only [hlt, hlt', ↓reduceIte, e0]
        · have nlt' : ¬ j < 2 * N - 5 := fun h => hlt (Nat.sub_lt_left_of_lt_add hgeN (by rwa [← h2N5]))
          simp only [hlt, nlt', ↓reduceIte]

private theorem row000_m2_formula (m' : Nat) (hm' : 2 ≤ m')
    (hm1 : ∀ j < 2 ^ (m' + 1) - 1, row000 (2 ^ m' - 1) j = (j != 2))
    (hm3 : row000 (2 ^ m' - 3) 0 = true ∧ row000 (2 ^ m' - 3) 1 = true) :
    ∀ j < 2 ^ (m' + 2) - 3,
      row000 (2 ^ (m' + 1) - 2) j =
        if j < 2 ^ (m' + 1) then (j == 0) || (j == 1) || (j == 4)
        else if j = 2 ^ (m' + 1) then false
        else row000 (2 ^ m' - 2) (j - 2 ^ (m' + 1)) := by
  have h4 : 4 ≤ 2 ^ m' := pow2_ge4 m' hm'
  have h2m1 : 2 ^ (m' + 1) = 2 * 2 ^ m' := pow2_succ_eq m'
  have h2m2 : 2 ^ (m' + 2) = 4 * 2 ^ m' := pow2_add2_eq m'
  have h8 : 8 ≤ 2 ^ (m' + 1) := by rw [h2m1]; exact Nat.mul_le_mul_left 2 h4
  have h16 : 16 ≤ 2 ^ (m' + 2) := by rw [h2m2]; exact Nat.mul_le_mul_left 4 h4
  have h_step30_prev : ∀ j < 2 ^ (m' + 1) - 3,
      row000 (2 ^ m' - 2) j = stepECA 30 (2 ^ (m' + 1) - 5) (row000 (2 ^ m' - 3)) j := by
    intro j hj
    have hw5 : 2 ^ (m' + 1) - 5 = 2 * (2 ^ m' - 3) + 1 := by
      rw [h2m1, Nat.mul_sub_left_distrib, ← Nat.sub_add_comm (Nat.le_trans (by decide : 6 ≤ 8) (h2m1 ▸ h8)),
          Nat.sub_add_eq (2 * 2 ^ m' + 1) 1 5, Nat.add_sub_cancel]
    rw [hw5]
    by_cases hm2 : m' = 2
    · subst hm2
      have hchk : allBelow 5 (fun j => (base000 2).testBit j == stepECA 30 3 (fun i => (base000 1).testBit i) j) = true := by decide +kernel
      have h1 := beq_iff_eq.mp (Rule30StripCertificates.allBelow_spec hchk j hj)
      rw [row000_le4 2 j (by decide), h1]; unfold stepECA
      rw [tripleAt_congr 3 _ (row000 1) (fun i _ => (row000_le4 1 i (by decide)).symm)]
    · have hm3ge : 3 ≤ m' := Nat.lt_of_le_of_ne hm' (Ne.symm hm2)
      have heq : m' = (m' - 1) + 1 := (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) hm3ge)).symm
      rw [heq]
      exact row000_m2 (m' - 1) j (Nat.le_sub_of_add_le hm3ge)
  have hprev_eq : ∀ i < 2 * 2 ^ (m' + 1) - 5, row000 (2 ^ (m' + 1) - 3) i =
      (if i < 2 ^ (m' + 1) - 1 then (i != 2)
       else if i = 2 ^ (m' + 1) - 1 then false
       else row000 (2 ^ m' - 3) (i - 2 ^ (m' + 1))) := by
    intro i _
    have hsplit : 2 ^ (m' + 1) - 3 = 2 ^ m' + (2 ^ m' - 3) := by
      rw [h2m1, Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 3 ≤ 4) h4)]
    have hadd : 2 + (2 ^ m' - 3) = 2 ^ m' - 1 := by
      apply Nat.eq_sub_of_add_eq
      rw [Nat.add_assoc, Nat.add_comm 2, Nat.add_assoc, show 1 + 2 = 3 by rfl, Nat.sub_add_cancel (Nat.le_trans (by decide : 3 ≤ 4) h4)]
    have hlenL : 2 * (2 + (2 ^ m' - 3)) + 1 = 2 ^ (m' + 1) - 1 := by
      rw [hadd, Nat.mul_sub_left_distrib, ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 8) (h2m1 ▸ h8)),
          Nat.sub_add_eq (2 * 2 ^ m' + 1) 1 1, Nat.add_sub_cancel, h2m1]
    have hgap1 : 2 ^ (m' + 1) - 5 - 2 * (2 ^ m' - 3) = 1 := by
      rw [h2m1, Nat.mul_sub_left_distrib, Nat.sub_sub]
      symm; apply Nat.eq_sub_of_add_eq
      rw [← Nat.add_assoc, Nat.add_comm (1 + 5), Nat.sub_add_cancel (Nat.le_trans (by decide : 6 ≤ 8) (h2m1 ▸ h8))]
    have hadd1 : 2 ^ (m' + 1) - 1 + 1 = 2 ^ (m' + 1) := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 8) h8)
    rw [hsplit, row000_concat m' (2 ^ m' - 3) i hm' (Nat.le_sub_of_add_le h4) (Nat.le_refl _)]
    unfold concatRow
    rw [hlenL, hgap1, hadd]
    by_cases h1 : i < 2 ^ (m' + 1) - 1
    · simp only [h1, ↓reduceIte]; exact hm1 i h1
    · by_cases h2 : i = 2 ^ (m' + 1) - 1
      · subst h2; simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
      · have hgt : 2 ^ (m' + 1) ≤ i := by
          have := Nat.lt_iff_add_one_le.mp (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2))
          rwa [hadd1] at this
        simp only [h1, h2, hadd1, Nat.not_lt.mpr hgt, ↓reduceIte]
  intro j hj
  have h2_2m1 : 2 * 2 ^ (m' + 1) = 2 ^ (m' + 2) := (pow2_succ_eq (m' + 1)).symm
  have hw5 : 2 * (2 ^ (m' + 1) - 3) + 1 = 2 * 2 ^ (m' + 1) - 5 := by
    rw [Nat.mul_sub_left_distrib, ← Nat.sub_add_comm (Nat.le_trans (by decide : 6 ≤ 16) (h2_2m1.symm ▸ h16)),
        Nat.sub_add_eq (2 * 2 ^ (m' + 1) + 1) 1 5, Nat.add_sub_cancel]
  rw [row000_m2 m' j hm', hw5]
  unfold stepECA
  rw [tripleAt_congr (2 * 2 ^ (m' + 1) - 5) (row000 (2 ^ (m' + 1) - 3)) _ hprev_eq j,
      step30_m2_glue (2 ^ (m' + 1)) j h8 (h2_2m1.symm ▸ hj) (row000 (2 ^ m' - 3)) hm3.1]
  by_cases hjL : j < 2 ^ (m' + 1)
  · simp only [hjL, ↓reduceIte]
  · by_cases hje : j = 2 ^ (m' + 1)
    · simp only [hje, ↓reduceIte]
    · have hsub_lt : j - 2 ^ (m' + 1) < 2 ^ (m' + 1) - 3 := by
        apply Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hjL)
        rwa [← Nat.add_sub_assoc (Nat.le_trans (by decide : 3 ≤ 8) h8), ← Nat.two_mul, h2_2m1]
      simp only [hjL, hje, ↓reduceIte, h_step30_prev (j - 2 ^ (m' + 1)) hsub_lt]

private theorem inv000_hm0_concat (m' : Nat) (hm' : 2 ≤ m')
    (hm0 : ∀ j < 2 ^ (m' + 1) + 1, row000 (2 ^ m') j = ((j == 0) || (j == 1) || (j == 4) || (j == 2 ^ (m' + 1)))) :
    ∀ j < 2 ^ (m' + 1) + 1,
      row000 (2 ^ m') j = concatRow 5 (2 ^ (m' + 1) - 5) (row000 2) (row000 0) j := by
  have h8 : 8 ≤ 2 ^ (m' + 1) := by rw [pow2_succ_eq]; exact Nat.mul_le_mul_left 2 (pow2_ge4 m' hm')
  have h5_add : 5 + (2 ^ (m' + 1) - 5) = 2 ^ (m' + 1) := Nat.add_sub_of_le (Nat.le_trans (by decide : 5 ≤ 8) h8)
  intro j hj
  rw [hm0 j hj]; unfold concatRow; rw [h5_add]
  match j with
  | 0 => simp only [show 0 < 5 by decide, ↓reduceIte, row000_2]; rfl
  | 1 => simp only [show 1 < 5 by decide, ↓reduceIte, row000_2]; rfl
  | 2 =>
    have n2 : (2 == 2 ^ (m' + 1)) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 8) h8))
    simp only [show 2 < 5 by decide, ↓reduceIte, row000_2, n2]; rfl
  | 3 =>
    have n3 : (3 == 2 ^ (m' + 1)) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 3 < 8) h8))
    simp only [show 3 < 5 by decide, ↓reduceIte, row000_2, n3]; rfl
  | 4 => simp only [show 4 < 5 by decide, ↓reduceIte, row000_2]; rfl
  | k + 5 =>
    have n5 : ¬ k + 5 < 5 := Nat.not_lt.mpr (Nat.le_add_left 5 k)
    have hne0 : (k + 5 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
    have hne1 : (k + 5 == 1) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_add_left 5 k)))
    have hne4 : (k + 5 == 4) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 4 < 5) (Nat.le_add_left 5 k)))
    by_cases hmid : k + 5 < 2 ^ (m' + 1)
    · have hneN : (k + 5 == 2 ^ (m' + 1)) = false := beq_false_of_ne (Nat.ne_of_lt hmid)
      simp only [n5, hmid, ↓reduceIte, hne0, hne1, hne4, hneN]; rfl
    · have hje : k + 5 = 2 ^ (m' + 1) := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hmid)
      rw [hje]
      simp only [Nat.not_lt.mpr (Nat.le_trans (by decide : 5 ≤ 8) h8), Nat.lt_irrefl, ↓reduceIte,
                 Nat.sub_self, row000_0, beq_self_eq_true, Bool.or_true]; rfl

private theorem inv000_step_iso (m' : Nat) (hm' : 2 ≤ m')
    (hiso : IsolatedAfter4 (2 ^ (m' + 1) - 3) (row000 (2 ^ m' - 2)))
    (h_m2_formula : ∀ j < 2 ^ (m' + 2) - 3, row000 (2 ^ (m' + 1) - 2) j =
      if j < 2 ^ (m' + 1) then (j == 0) || (j == 1) || (j == 4)
      else if j = 2 ^ (m' + 1) then false
      else row000 (2 ^ m' - 2) (j - 2 ^ (m' + 1))) :
    IsolatedAfter4 (2 ^ (m' + 2) - 3) (row000 (2 ^ (m' + 1) - 2)) := by
  have h8 : 8 ≤ 2 ^ (m' + 1) := by rw [pow2_succ_eq]; exact Nat.mul_le_mul_left 2 (pow2_ge4 m' hm')
  have h2_2m1 : 2 * 2 ^ (m' + 1) = 2 ^ (m' + 2) := (pow2_succ_eq (m' + 1)).symm
  have h13 : 13 ≤ 2 ^ (m' + 2) - 3 := Nat.le_sub_of_add_le (by rw [← h2_2m1]; exact Nat.mul_le_mul_left 2 h8)
  have h5_prev : 5 ≤ 2 ^ (m' + 1) - 3 := Nat.le_sub_of_add_le h8
  refine ⟨fun _ => by rw [h_m2_formula 0 (Nat.lt_of_lt_of_le (by decide : 0 < 13) h13)]; simp only [Nat.lt_of_lt_of_le (by decide : 0 < 8) h8, ↓reduceIte]; rfl,
          fun _ => by rw [h_m2_formula 1 (Nat.lt_of_lt_of_le (by decide : 1 < 13) h13)]; simp only [Nat.lt_of_lt_of_le (by decide : 1 < 8) h8, ↓reduceIte]; rfl,
          fun _ => by rw [h_m2_formula 2 (Nat.lt_of_lt_of_le (by decide : 2 < 13) h13)]; simp only [Nat.lt_of_lt_of_le (by decide : 2 < 8) h8, ↓reduceIte]; rfl,
          fun _ => by rw [h_m2_formula 3 (Nat.lt_of_lt_of_le (by decide : 3 < 13) h13)]; simp only [Nat.lt_of_lt_of_le (by decide : 3 < 8) h8, ↓reduceIte]; rfl,
          fun _ => by rw [h_m2_formula 4 (Nat.lt_of_lt_of_le (by decide : 4 < 13) h13)]; simp only [Nat.lt_of_lt_of_le (by decide : 4 < 8) h8, ↓reduceIte]; rfl,
          fun j h4j hj htrue => ?_⟩
  rw [h_m2_formula j hj] at htrue
  by_cases hjL : j < 2 ^ (m' + 1)
  · simp only [hjL, ↓reduceIte] at htrue
    have hj4 : j = 4 := by
      rcases Bool.or_eq_true_iff.mp htrue with h01 | h4
      · rcases Bool.or_eq_true_iff.mp h01 with h0 | h1
        · exact absurd (beq_iff_eq.mp h0 ▸ h4j) (Nat.not_le.mpr (by decide))
        · exact absurd (beq_iff_eq.mp h1 ▸ h4j) (Nat.not_le.mpr (by decide))
      · exact beq_iff_eq.mp h4
    subst hj4
    exact ⟨fun _ => by rw [h_m2_formula 5 (Nat.lt_of_lt_of_le (by decide : 5 < 13) h13)]; simp only [Nat.lt_of_lt_of_le (by decide : 5 < 8) h8, ↓reduceIte]; rfl,
           fun _ => by rw [h_m2_formula 6 (Nat.lt_of_lt_of_le (by decide : 6 < 13) h13)]; simp only [Nat.lt_of_lt_of_le (by decide : 6 < 8) h8, ↓reduceIte]; rfl⟩
  · by_cases hje : j = 2 ^ (m' + 1)
    · simp only [hje, Nat.lt_irrefl, ↓reduceIte] at htrue; exact Bool.noConfusion htrue
    · simp only [hjL, hje, ↓reduceIte] at htrue
      have hge : 2 ^ (m' + 1) ≤ j := Nat.le_of_not_lt hjL
      have hgt : 2 ^ (m' + 1) < j := Nat.lt_of_le_of_ne hge (Ne.symm hje)
      let u := j - 2 ^ (m' + 1)
      have hu_pos : 1 ≤ u := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hgt)
      have hult : u < 2 ^ (m' + 1) - 3 := by
        apply Nat.sub_lt_left_of_lt_add hge
        rwa [← Nat.add_sub_assoc (Nat.le_trans (by decide : 3 ≤ 8) h8), ← Nat.two_mul, h2_2m1]
      have a1 : ¬ j + 1 < 2 ^ (m' + 1) := Nat.not_lt.mpr (Nat.le_trans hge (Nat.le_succ j))
      have b1 : j + 1 ≠ 2 ^ (m' + 1) := Nat.ne_of_gt (Nat.lt_of_le_of_lt hge (Nat.lt_succ_self j))
      have c1 : j + 1 - 2 ^ (m' + 1) = u + 1 := Nat.sub_add_comm hge
      have a2 : ¬ j + 2 < 2 ^ (m' + 1) := Nat.not_lt.mpr (Nat.le_trans hge (Nat.le_add_right j 2))
      have b2 : j + 2 ≠ 2 ^ (m' + 1) := Nat.ne_of_gt (Nat.lt_of_le_of_lt hge (Nat.lt_add_of_pos_right (by decide : 0 < 2)))
      have c2 : j + 2 - 2 ^ (m' + 1) = u + 2 := Nat.sub_add_comm hge
      by_cases hu4 : u < 4
      · have hu1 : u = 1 := by
          have h2f := hiso.2.2.1 (Nat.lt_of_lt_of_le (by decide : 2 < 5) h5_prev)
          have h3f := hiso.2.2.2.1 (Nat.lt_of_lt_of_le (by decide : 3 < 5) h5_prev)
          change row000 (2 ^ m' - 2) u = true at htrue
          generalize hu_val : u = v at hu_pos hu4 htrue
          match v with
          | 0 => exact absurd hu_pos (Nat.not_le.mpr (by decide))
          | 1 => rfl
          | 2 => rw [h2f] at htrue; exact Bool.noConfusion htrue
          | 3 => rw [h3f] at htrue; exact Bool.noConfusion htrue
          | n + 4 => exact absurd hu4 (Nat.not_lt.mpr (Nat.le_add_left 4 n))
        rw [hu1] at c1 c2
        exact ⟨fun h1 => by rw [h_m2_formula (j + 1) h1]; simp only [a1, b1, c1, ↓reduceIte]; exact hiso.2.2.1 (Nat.lt_of_lt_of_le (by decide : 2 < 5) h5_prev),
               fun h2 => by rw [h_m2_formula (j + 2) h2]; simp only [a2, b2, c2, ↓reduceIte]; exact hiso.2.2.2.1 (Nat.lt_of_lt_of_le (by decide : 3 < 5) h5_prev)⟩
      · have hg := hiso.2.2.2.2.2 u (Nat.le_of_not_lt hu4) hult htrue
        exact ⟨fun h1 => by
                 rw [h_m2_formula (j + 1) h1]; simp only [a1, b1, c1, ↓reduceIte]
                 exact hg.1 (by rw [← c1]; apply Nat.sub_lt_left_of_lt_add (Nat.le_trans hge (Nat.le_succ j))
                                rwa [← Nat.add_sub_assoc (Nat.le_trans (by decide : 3 ≤ 8) h8), ← Nat.two_mul, h2_2m1]),
               fun h2 => by
                 rw [h_m2_formula (j + 2) h2]; simp only [a2, b2, c2, ↓reduceIte]
                 exact hg.2 (by rw [← c2]; apply Nat.sub_lt_left_of_lt_add (Nat.le_trans hge (Nat.le_add_right j 2))
                                rwa [← Nat.add_sub_assoc (Nat.le_trans (by decide : 3 ≤ 8) h8), ← Nat.two_mul, h2_2m1])⟩

private theorem inv000_step_val (m' : Nat) (hm' : 2 ≤ m')
    (hm0 : ∀ j < 2 ^ (m' + 1) + 1, row000 (2 ^ m') j = ((j == 0) || (j == 1) || (j == 4) || (j == 2 ^ (m' + 1))))
    (hval : ∀ t < 2 ^ m', ValidStep 0 (2 * t + 1) (row000 t) (row000 (t + 1)))
    (hiso' : IsolatedAfter4 (2 ^ (m' + 2) - 3) (row000 (2 ^ (m' + 1) - 2))) :
    ∀ t < 2 ^ (m' + 1), ValidStep 0 (2 * t + 1) (row000 t) (row000 (t + 1)) := by
  have h4 : 4 ≤ 2 ^ m' := pow2_ge4 m' hm'
  have h2m1 : 2 ^ (m' + 1) = 2 * 2 ^ m' := pow2_succ_eq m'
  have h2m2 : 2 ^ (m' + 2) = 4 * 2 ^ m' := pow2_add2_eq m'
  have h8 : 8 ≤ 2 ^ (m' + 1) := by rw [h2m1]; exact Nat.mul_le_mul_left 2 h4
  have h16 : 16 ≤ 2 ^ (m' + 2) := by rw [h2m2]; exact Nat.mul_le_mul_left 4 h4
  have hm0_concat := inv000_hm0_concat m' hm' hm0
  have hm1' : ∀ j < 2 ^ (m' + 2) - 1, row000 (2 ^ (m' + 1) - 1) j = (j != 2) :=
    fun j _ => row000_m1 m' j hm'
  intro t ht
  by_cases hlt : t < 2 ^ m'
  · exact hval t hlt
  · have hge : 2 ^ m' ≤ t := Nat.le_of_not_lt hlt
    by_cases hconc : t < 2 ^ (m' + 1) - 3
    · let s := t - 2 ^ m'
      have hts : t = 2 ^ m' + s := (Nat.add_sub_of_le hge).symm
      have hs_lt3 : s < 2 ^ m' - 3 := by
        apply Nat.sub_lt_left_of_lt_add hge
        rwa [← Nat.add_sub_assoc (Nat.le_trans (by decide : 3 ≤ 4) h4), ← Nat.two_mul, ← h2m1]
      have hs1_le3 : s + 1 ≤ 2 ^ m' - 3 := hs_lt3
      have h2s_le : 5 + 2 * s + 2 ≤ 2 ^ (m' + 1) := by
        have h1 : 2 * (s + 1) ≤ 2 * (2 ^ m' - 3) := Nat.mul_le_mul_left 2 hs1_le3
        rw [Nat.mul_sub_left_distrib, ← h2m1] at h1
        have h6 : 6 ≤ 2 ^ (m' + 1) := Nat.le_trans (by decide : 6 ≤ 8) h8
        have := Nat.add_le_add_left h1 5
        rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at this
        exact Nat.le_trans this (Nat.le_trans (Nat.add_le_add_right (by decide : 5 ≤ 6) _) (Nat.le_of_eq (Nat.add_sub_of_le h6)))
      have hgap_step : 2 ^ (m' + 1) - 5 - 2 * s = 2 ^ (m' + 1) - 5 - 2 * (s + 1) + 2 := by
        rw [Nat.sub_sub, Nat.sub_sub, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
        symm; apply Nat.eq_sub_of_add_eq
        have h1 := Nat.sub_add_cancel h2s_le
        simpa only [Nat.add_assoc, Nat.add_left_comm 2, Nat.add_comm 2] using h1
      have hw : 2 * (2 ^ m' + s) + 1 = (2 * (2 + s) + 1) + (2 ^ (m' + 1) - 5 - 2 * (s + 1)) + 2 + (2 * s + 1) := by
        rw [Nat.add_assoc (2 * (2 + s) + 1) _ 2, ← hgap_step, Nat.sub_sub, Nat.mul_add, Nat.mul_add]
        have hle : 5 + 2 * s ≤ 2 ^ (m' + 1) := Nat.le_trans (Nat.le_add_right _ 2) h2s_le
        rw [show 2 * 2 + 2 * s + 1 = 5 + 2 * s by rw [Nat.add_right_comm, show 2 * 2 + 1 = 5 by rfl],
            Nat.add_sub_of_le hle, h2m1, Nat.add_assoc]
      have h2s_lt : 2 + s < 2 ^ m' := by
        have := Nat.add_lt_add_left hs_lt3 2
        have h3 : 2 + (2 ^ m' - 3) ≤ 2 ^ m' := by
          rw [Nat.add_comm]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) _) (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (by decide : 3 ≤ 4) h4)))
        exact Nat.lt_of_lt_of_le this h3
      have hs_lt : s < 2 ^ m' := Nat.lt_of_lt_of_le hs_lt3 (Nat.sub_le _ 3)
      rw [hts, Nat.add_assoc]
      have hp : ∀ j < 2 * (2 ^ m' + s) + 1,
          row000 (2 ^ m' + s) j = concatRow (2 * (2 + s) + 1) ((2 ^ (m' + 1) - 5 - 2 * (s + 1)) + 2) (row000 (2 + s)) (row000 s) j := by
        intro j hj
        by_cases hs0 : s = 0
        · rw [← hgap_step, hs0, Nat.add_zero, Nat.mul_zero, Nat.sub_zero]
          exact hm0_concat j (by rw [hs0, Nat.add_zero (2 ^ m'), ← h2m1] at hj; exact hj)
        · rw [row000_concat m' s j hm' (Nat.pos_of_ne_zero hs0) (Nat.le_of_lt hs_lt3), hgap_step]
      have hn : ∀ j < 2 * (2 ^ m' + s) + 1 + 2,
          row000 (2 ^ m' + (s + 1)) j = concatRow (2 * (2 + s) + 1 + 2) (2 ^ (m' + 1) - 5 - 2 * (s + 1)) (row000 (2 + s + 1)) (row000 (s + 1)) j := by
        intro j _
        rw [row000_concat m' (s + 1) j hm' (Nat.succ_le_succ (Nat.zero_le _)) hs1_le3,
            ← Nat.add_assoc 2 s 1, show 2 * (2 + s + 1) + 1 = 2 * (2 + s) + 1 + 2 by rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm]]
      apply validStep_congr 0 (2 * (2 ^ m' + s) + 1) _ _ _ _ (fun j hj => (hp j hj).symm) (fun j hj => (hn j hj).symm)
      rw [hw]
      exact concatRow_validStep 0 (2 * (2 + s) + 1) (2 ^ (m' + 1) - 5 - 2 * (s + 1)) (2 * s + 1)
        (row000 (2 + s)) (row000 (2 + s + 1)) (row000 s) (row000 (s + 1))
        (hval (2 + s) h2s_lt) (hval s hs_lt)
    · have hge3 : 2 ^ (m' + 1) - 3 ≤ t := Nat.le_of_not_lt hconc
      by_cases ht3 : t = 2 ^ (m' + 1) - 3
      · subst ht3
        have h3_2 : 2 ^ (m' + 1) - 3 + 1 = 2 ^ (m' + 1) - 2 := by
          rw [← Nat.sub_add_comm (Nat.le_trans (by decide : 3 ≤ 8) h8), Nat.sub_add_eq (2 ^ (m' + 1) + 1) 1 2, Nat.add_sub_cancel]
        have hnext : ∀ j < 2 * (2 ^ (m' + 1) - 3) + 1 + 2,
            row000 (2 ^ (m' + 1) - 3 + 1) j = stepECA 30 (2 * (2 ^ (m' + 1) - 3) + 1) (row000 (2 ^ (m' + 1) - 3)) j := by
          intro j _; rw [h3_2]; exact row000_m2 m' j hm'
        exact validStep_congr 0 _ _ _ _ _ (fun _ _ => rfl) (fun j hj => (hnext j hj).symm)
          (validStep_of_eca 0 30 _ _ (by decide))
      · have hge2 : 2 ^ (m' + 1) - 2 ≤ t := by
          have := Nat.lt_iff_add_one_le.mp (Nat.lt_of_le_of_ne hge3 (Ne.symm ht3))
          have h3_2 : 2 ^ (m' + 1) - 3 + 1 = 2 ^ (m' + 1) - 2 := by
            rw [← Nat.sub_add_comm (Nat.le_trans (by decide : 3 ≤ 8) h8), Nat.sub_add_eq (2 ^ (m' + 1) + 1) 1 2, Nat.add_sub_cancel]
          rwa [h3_2] at this
        by_cases ht2 : t = 2 ^ (m' + 1) - 2
        · subst ht2
          have h2_1 : 2 ^ (m' + 1) - 2 + 1 = 2 ^ (m' + 1) - 1 := by
            rw [← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 8) h8), Nat.sub_add_eq (2 ^ (m' + 1) + 1) 1 1, Nat.add_sub_cancel]
          have hw : 2 * (2 ^ (m' + 1) - 2) + 1 = 2 ^ (m' + 2) - 3 := by
            rw [Nat.mul_sub_left_distrib, ← pow2_succ_eq (m' + 1),
                ← Nat.sub_add_comm (Nat.le_trans (by decide : 4 ≤ 16) h16),
                Nat.sub_add_eq (2 ^ (m' + 2) + 1) 1 3, Nat.add_sub_cancel]
          have hnext : ∀ j < 2 * (2 ^ (m' + 1) - 2) + 1 + 2,
              row000 (2 ^ (m' + 1) - 2 + 1) j = stepECA 31 (2 * (2 ^ (m' + 1) - 2) + 1) (row000 (2 ^ (m' + 1) - 2)) j := by
            intro j hj
            rw [h2_1, row000_m1 m' j hm', hw]
            exact (step31_of_isolated (2 ^ (m' + 2) - 3) (row000 (2 ^ (m' + 1) - 2)) (Nat.le_sub_of_add_le (Nat.le_trans (by decide : 5 + 3 ≤ 16) h16)) hiso' j (hw ▸ hj)).symm
          exact validStep_congr 0 _ _ _ _ _ (fun _ _ => rfl) (fun j hj => (hnext j hj).symm)
            (validStep_of_eca 0 31 _ _ (by decide))
        · have ht1 : t = 2 ^ (m' + 1) - 1 := by
            have hgt2 := Nat.lt_iff_add_one_le.mp (Nat.lt_of_le_of_ne hge2 (Ne.symm ht2))
            have h2_1 : 2 ^ (m' + 1) - 2 + 1 = 2 ^ (m' + 1) - 1 := by
              rw [← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 8) h8), Nat.sub_add_eq (2 ^ (m' + 1) + 1) 1 1, Nat.add_sub_cancel]
            rw [h2_1] at hgt2
            exact Nat.le_antisymm (Nat.le_sub_of_add_le ht) hgt2
          subst ht1
          have h1_0 : 2 ^ (m' + 1) - 1 + 1 = 2 ^ (m' + 1) := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 8) h8)
          have hw : 2 * (2 ^ (m' + 1) - 1) + 1 = 2 ^ (m' + 2) - 1 := by
            rw [Nat.mul_sub_left_distrib, ← pow2_succ_eq (m' + 1),
                ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 16) h16),
                Nat.sub_add_eq (2 ^ (m' + 2) + 1) 1 1, Nat.add_sub_cancel]
          have hnext : ∀ j < 2 * (2 ^ (m' + 1) - 1) + 1 + 2,
              row000 (2 ^ (m' + 1) - 1 + 1) j = stepECA 30 (2 * (2 ^ (m' + 1) - 1) + 1) (row000 (2 ^ (m' + 1) - 1)) j := by
            intro j hj
            rw [h1_0, row000_m0 m' j hm', hw]
            unfold stepECA
            rw [tripleAt_congr (2 ^ (m' + 2) - 1) (row000 (2 ^ (m' + 1) - 1)) (fun i => i != 2) (fun i hi => hm1' i hi) j]
            have hj' : j < 2 ^ (m' + 2) + 1 := by
              rw [hw, ← Nat.sub_add_comm (Nat.le_trans (by decide : 1 ≤ 16) h16),
                  Nat.add_sub_assoc (by decide : 1 ≤ 2)] at hj; exact hj
            exact (step30_ne2_full (2 ^ (m' + 2)) j (Nat.le_trans (by decide : 8 ≤ 16) h16) hj').symm
          exact validStep_congr 0 _ _ _ _ _ (fun _ _ => rfl) (fun j hj => (hnext j hj).symm)
            (validStep_of_eca 0 30 _ _ (by decide))

private theorem inv000_sum_arith (S S2 m p2 p3 : Nat) (hm : 2 ≤ m) (hp2 : 4 ≤ p2) (hle : 2 * p2 ≤ 20 * p3)
    (hS : S = 20 * p3 - 2 * p2 + 1)
    (hd : S2 + (2 * m - 1) + (2 * p2 - 2) = S) :
    S + (S - 4 + S2) + (2 * (m + 1) - 1 + (4 * p2 - 2)) = 20 * (3 * p3) - 4 * p2 + 1 := by
  omega

private theorem inv000_step_wt_sum (m' : Nat) (hm' : 2 ≤ m')
    (hiso : IsolatedAfter4 (2 ^ (m' + 1) - 3) (row000 (2 ^ m' - 2)))
    (hm0 : ∀ j < 2 ^ (m' + 1) + 1, row000 (2 ^ m') j = ((j == 0) || (j == 1) || (j == 4) || (j == 2 ^ (m' + 1))))
    (hwt_m2 : rowWeight (2 ^ (m' + 1) - 3) (row000 (2 ^ m' - 2)) = 2 * m' - 1)
    (hsum : sumNat (2 ^ m') (fun t => rowWeight (2 * t + 1) (row000 t)) = 20 * 3 ^ (m' - 2) - 2 ^ (m' + 1) + 1)
    (h_m2_formula : ∀ j < 2 ^ (m' + 2) - 3, row000 (2 ^ (m' + 1) - 2) j =
      if j < 2 ^ (m' + 1) then (j == 0) || (j == 1) || (j == 4)
      else if j = 2 ^ (m' + 1) then false
      else row000 (2 ^ m' - 2) (j - 2 ^ (m' + 1))) :
    rowWeight (2 ^ (m' + 2) - 3) (row000 (2 ^ (m' + 1) - 2)) = 2 * (m' + 1) - 1 ∧
    sumNat (2 ^ (m' + 1)) (fun t => rowWeight (2 * t + 1) (row000 t)) =
      20 * 3 ^ (m' + 1 - 2) - 2 ^ (m' + 2) + 1 := by
  have h4 : 4 ≤ 2 ^ m' := pow2_ge4 m' hm'
  have h2m1 : 2 ^ (m' + 1) = 2 * 2 ^ m' := pow2_succ_eq m'
  have h2m2 : 2 ^ (m' + 2) = 4 * 2 ^ m' := pow2_add2_eq m'
  have h8 : 8 ≤ 2 ^ (m' + 1) := by rw [h2m1]; exact Nat.mul_le_mul_left 2 h4
  have h16 : 16 ≤ 2 ^ (m' + 2) := by rw [h2m2]; exact Nat.mul_le_mul_left 4 h4
  have hm0_concat := inv000_hm0_concat m' hm' hm0
  have h2_2m1 : 2 * 2 ^ (m' + 1) = 2 ^ (m' + 2) := (pow2_succ_eq (m' + 1)).symm
  have hwt_m2' : rowWeight (2 ^ (m' + 2) - 3) (row000 (2 ^ (m' + 1) - 2)) = 2 * (m' + 1) - 1 := by
    unfold rowWeight
    have hsp_main : 2 ^ (m' + 2) - 3 = 2 ^ (m' + 1) + (2 ^ (m' + 1) - 3) := by
      rw [← h2_2m1, Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 3 ≤ 8) h8)]
    rw [hsp_main, sumNat_add]
    have hL : sumNat (2 ^ (m' + 1)) (fun j => (row000 (2 ^ (m' + 1) - 2) j).toNat) = 3 := by
      conv => lhs; arg 1; rw [← Nat.add_sub_of_le (Nat.le_trans (by decide : 5 ≤ 8) h8)]
      rw [sumNat_add]
      have h5 : sumNat 5 (fun j => (row000 (2 ^ (m' + 1) - 2) j).toNat) = 3 := by
        have hcon : sumNat 5 (fun j => (row000 (2 ^ (m' + 1) - 2) j).toNat) =
                    sumNat 5 (fun j => ((j == 0) || (j == 1) || (j == 4)).toNat) :=
          sumNat_congr 5 _ _ (fun j hj => by
            have hj1 : j < 2 ^ (m' + 1) := Nat.lt_of_lt_of_le hj (Nat.le_trans (by decide : 5 ≤ 8) h8)
            rw [h_m2_formula j (Nat.lt_of_lt_of_le hj1 (Nat.le_sub_of_add_le (by rw [← h2_2m1, Nat.two_mul]; exact Nat.add_le_add_left (Nat.le_trans (by decide : 3 ≤ 8) h8) _)))]
            simp only [hj1, ↓reduceIte])
        rw [hcon]; rfl
      have hz : sumNat (2 ^ (m' + 1) - 5) (fun i => (row000 (2 ^ (m' + 1) - 2) (5 + i)).toNat) = 0 :=
        sumNat_zero _ _ (fun i hi => by
          have lt1 : 5 + i < 2 ^ (m' + 1) := by
            have := Nat.add_lt_add_left hi 5; rwa [Nat.add_sub_of_le (Nat.le_trans (by decide : 5 ≤ 8) h8)] at this
          have lt2 : 5 + i < 2 ^ (m' + 2) - 3 :=
            Nat.lt_of_lt_of_le lt1 (Nat.le_sub_of_add_le (by rw [← h2_2m1, Nat.two_mul]; exact Nat.add_le_add_left (Nat.le_trans (by decide : 3 ≤ 8) h8) _))
          rw [h_m2_formula (5 + i) lt2]
          have n0 : (5 + i == 0) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 5) (Nat.le_add_right 5 i)))
          have n1 : (5 + i == 1) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_add_right 5 i)))
          have n4 : (5 + i == 4) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 4 < 5) (Nat.le_add_right 5 i)))
          simp only [lt1, ↓reduceIte, n0, n1, n4]; rfl)
      rw [h5, hz]
    have hsp34 : 2 ^ (m' + 1) - 3 = 1 + (2 ^ (m' + 1) - 4) := by
      have h4le : 4 ≤ 2 ^ (m' + 1) := Nat.le_trans (by decide : 4 ≤ 8) h8
      symm; apply Nat.eq_sub_of_add_eq
      rw [Nat.add_assoc, Nat.add_comm (2 ^ (m' + 1) - 4) 3, ← Nat.add_assoc, show 1 + 3 = 4 by rfl, Nat.add_sub_of_le h4le]
    have hR : sumNat (2 ^ (m' + 1) - 3) (fun i => (row000 (2 ^ (m' + 1) - 2) (2 ^ (m' + 1) + i)).toNat) =
              rowWeight (2 ^ (m' + 1) - 3) (row000 (2 ^ m' - 2)) - 1 := by
      have hfull : rowWeight (2 ^ (m' + 1) - 3) (row000 (2 ^ m' - 2)) =
                   1 + sumNat (2 ^ (m' + 1) - 4) (fun i => (row000 (2 ^ m' - 2) (1 + i)).toNat) := by
        unfold rowWeight
        rw [hsp34, sumNat_add]
        simp only [sumNat, Nat.zero_add, hiso.1 (Nat.lt_of_lt_of_le (by decide : 0 < 5) (Nat.le_sub_of_add_le h8)), Bool.toNat_true]
      conv => lhs; arg 1; rw [hsp34]
      rw [sumNat_add]
      have h0z : sumNat 1 (fun i => (row000 (2 ^ (m' + 1) - 2) (2 ^ (m' + 1) + i)).toNat) = 0 := by
        simp only [sumNat, Nat.zero_add, Nat.add_zero]
        have hlt : 2 ^ (m' + 1) < 2 ^ (m' + 2) - 3 := by
          rw [hsp_main]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 5) (Nat.le_sub_of_add_le h8))
        rw [h_m2_formula (2 ^ (m' + 1)) hlt]; simp only [Nat.lt_irrefl, ↓reduceIte]; rfl
      have hrest : sumNat (2 ^ (m' + 1) - 4) (fun i => (row000 (2 ^ (m' + 1) - 2) (2 ^ (m' + 1) + (1 + i))).toNat) =
                   sumNat (2 ^ (m' + 1) - 4) (fun i => (row000 (2 ^ m' - 2) (1 + i)).toNat) :=
        sumNat_congr _ _ _ (fun i hi => by
          have h1i : 1 + i < 2 ^ (m' + 1) - 3 := by rw [hsp34]; exact Nat.add_lt_add_left hi 1
          have hlt : 2 ^ (m' + 1) + (1 + i) < 2 ^ (m' + 2) - 3 := by rw [hsp_main]; exact Nat.add_lt_add_left h1i _
          have n1 : ¬ 2 ^ (m' + 1) + (1 + i) < 2 ^ (m' + 1) := Nat.not_lt.mpr (Nat.le_add_right _ _)
          have n2 : 2 ^ (m' + 1) + (1 + i) ≠ 2 ^ (m' + 1) := Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right 1 i)))
          rw [h_m2_formula (2 ^ (m' + 1) + (1 + i)) hlt]
          simp only [n1, n2, ↓reduceIte, Nat.add_sub_cancel_left])
      rw [h0z, Nat.zero_add, hrest, hfull, Nat.add_comm 1, Nat.add_sub_cancel]
    rw [hL, hR, hwt_m2]
    have h2m_ge : 2 ≤ 2 * m' := Nat.le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul_left 2 hm')
    rw [Nat.sub_sub, Nat.add_comm 3, ← Nat.sub_add_comm h2m_ge, Nat.add_sub_assoc (by decide : 2 ≤ 3),
        Nat.mul_add, Nat.mul_one, Nat.add_sub_assoc (by decide : 1 ≤ 2)]
  refine ⟨hwt_m2', ?_⟩
  rw [h2m1, Nat.two_mul, sumNat_add, hsum]
  have hsp2 : 2 ^ m' = (2 ^ m' - 2) + 2 := (Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 4) h4)).symm
  conv => lhs; arg 2; arg 1; rw [hsp2]
  rw [sumNat_add]
  have hconcat_sum : sumNat (2 ^ m' - 2) (fun s => rowWeight (2 * (2 ^ m' + s) + 1) (row000 (2 ^ m' + s))) =
                     sumNat (2 ^ m' - 2) (fun s => rowWeight (2 * (2 + s) + 1) (row000 (2 + s))) +
                     sumNat (2 ^ m' - 2) (fun s => rowWeight (2 * s + 1) (row000 s)) := by
    have hwt_s : ∀ s < 2 ^ m' - 2,
        rowWeight (2 * (2 ^ m' + s) + 1) (row000 (2 ^ m' + s)) =
        rowWeight (2 * (2 + s) + 1) (row000 (2 + s)) + rowWeight (2 * s + 1) (row000 s) := by
      intro s hs
      have hs3 : s ≤ 2 ^ m' - 3 := by
        have h32 : 2 ^ m' - 3 + 1 = 2 ^ m' - 2 := by
          rw [← Nat.sub_add_comm (Nat.le_trans (by decide : 3 ≤ 4) h4), Nat.sub_add_eq (2 ^ m' + 1) 1 2, Nat.add_sub_cancel]
        rw [← h32] at hs; exact Nat.le_of_lt_succ hs
      have h5s : 5 + 2 * s ≤ 2 ^ (m' + 1) := by
        have h1 : 2 * s ≤ 2 * (2 ^ m' - 3) := Nat.mul_le_mul_left 2 hs3
        rw [Nat.mul_sub_left_distrib, ← h2m1] at h1
        exact Nat.le_trans (Nat.add_le_add_left h1 5) (Nat.le_trans (Nat.add_le_add_right (by decide : 5 ≤ 6) _) (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_trans (by decide : 6 ≤ 8) h8))))
      have hw : 2 * (2 ^ m' + s) + 1 = (2 * (2 + s) + 1) + (2 ^ (m' + 1) - 5 - 2 * s) + (2 * s + 1) := by
        rw [Nat.sub_sub, Nat.mul_add, Nat.mul_add,
            show 2 * 2 + 2 * s + 1 = 5 + 2 * s by rw [Nat.add_right_comm, show 2 * 2 + 1 = 5 by rfl],
            Nat.add_sub_of_le h5s, h2m1, Nat.add_assoc]
      rw [hw, ← concatRow_weight (2 * (2 + s) + 1) (2 ^ (m' + 1) - 5 - 2 * s) (2 * s + 1) (row000 (2 + s)) (row000 s)]
      apply sumNat_congr; intro j hj; congr 1
      by_cases hs0 : s = 0
      · subst hs0
        rw [Nat.add_zero, Nat.mul_zero, Nat.sub_zero]
        exact hm0_concat j (by rw [← hw, Nat.add_zero] at hj; rwa [h2m1])
      · exact row000_concat m' s j hm' (Nat.pos_of_ne_zero hs0) hs3
    rw [sumNat_congr _ _ _ hwt_s, total_add]
  have hshift2 : sumNat (2 ^ m' - 2) (fun s => rowWeight (2 * (2 + s) + 1) (row000 (2 + s))) =
                 sumNat (2 ^ m') (fun t => rowWeight (2 * t + 1) (row000 t)) - 4 := by
    have h01 : sumNat (2 ^ m') (fun t => rowWeight (2 * t + 1) (row000 t)) =
               sumNat 2 (fun t => rowWeight (2 * t + 1) (row000 t)) +
               sumNat (2 ^ m' - 2) (fun s => rowWeight (2 * (2 + s) + 1) (row000 (2 + s))) := by
      rw [← sumNat_add 2 (2 ^ m' - 2), Nat.add_sub_of_le (Nat.le_trans (by decide : 2 ≤ 4) h4)]
    have h2v : sumNat 2 (fun t => rowWeight (2 * t + 1) (row000 t)) = 4 := by
      simp only [sumNat, rowWeight, row000_0, row000_1]; rfl
    rw [h01, h2v, Nat.add_comm 4, Nat.add_sub_cancel]
  have hdrop2 : sumNat (2 ^ m' - 2) (fun s => rowWeight (2 * s + 1) (row000 s)) +
                rowWeight (2 ^ (m' + 1) - 3) (row000 (2 ^ m' - 2)) +
                rowWeight (2 ^ (m' + 1) - 1) (row000 (2 ^ m' - 1)) =
                sumNat (2 ^ m') (fun t => rowWeight (2 * t + 1) (row000 t)) := by
    have hsp : sumNat (2 ^ m') (fun t => rowWeight (2 * t + 1) (row000 t)) =
               sumNat (2 ^ m' - 2) (fun s => rowWeight (2 * s + 1) (row000 s)) +
               sumNat 2 (fun i => rowWeight (2 * (2 ^ m' - 2 + i) + 1) (row000 (2 ^ m' - 2 + i))) := by
      rw [← sumNat_add (2 ^ m' - 2) 2, Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 4) h4)]
    simp only [sumNat, Nat.zero_add, Nat.add_zero] at hsp
    have e1 : 2 * (2 ^ m' - 2) + 1 = 2 ^ (m' + 1) - 3 := by
      rw [Nat.mul_sub_left_distrib, ← h2m1, ← Nat.sub_add_comm (Nat.le_trans (by decide : 4 ≤ 8) h8),
          Nat.sub_add_eq (2 ^ (m' + 1) + 1) 1 3, Nat.add_sub_cancel]
    have e2 : 2 ^ m' - 2 + 1 = 2 ^ m' - 1 := by
      rw [← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 4) h4), Nat.sub_add_eq (2 ^ m' + 1) 1 1, Nat.add_sub_cancel]
    have e3 : 2 * (2 ^ m' - 1) + 1 = 2 ^ (m' + 1) - 1 := by
      rw [Nat.mul_sub_left_distrib, ← h2m1, ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 8) h8),
          Nat.sub_add_eq (2 ^ (m' + 1) + 1) 1 1, Nat.add_sub_cancel]
    rw [e1, e2, e3, ← Nat.add_assoc] at hsp
    exact hsp.symm
  have htail2 : sumNat 2 (fun i => rowWeight (2 * (2 ^ m' + (2 ^ m' - 2 + i)) + 1) (row000 (2 ^ m' + (2 ^ m' - 2 + i)))) =
                rowWeight (2 ^ (m' + 2) - 3) (row000 (2 ^ (m' + 1) - 2)) +
                rowWeight (2 ^ (m' + 2) - 1) (row000 (2 ^ (m' + 1) - 1)) := by
    simp only [sumNat, Nat.zero_add, Nat.add_zero]
    have e1 : 2 ^ m' + (2 ^ m' - 2) = 2 ^ (m' + 1) - 2 := by
      rw [← Nat.add_sub_assoc (Nat.le_trans (by decide : 2 ≤ 4) h4), ← Nat.two_mul, ← h2m1]
    have e2 : 2 * (2 ^ (m' + 1) - 2) + 1 = 2 ^ (m' + 2) - 3 := by
      rw [Nat.mul_sub_left_distrib, ← pow2_succ_eq (m' + 1), ← Nat.sub_add_comm (Nat.le_trans (by decide : 4 ≤ 16) h16),
          Nat.sub_add_eq (2 ^ (m' + 2) + 1) 1 3, Nat.add_sub_cancel]
    have e3 : 2 ^ m' + (2 ^ m' - 2 + 1) = 2 ^ (m' + 1) - 1 := by
      rw [← Nat.add_assoc, e1, ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 8) h8),
          Nat.sub_add_eq (2 ^ (m' + 1) + 1) 1 1, Nat.add_sub_cancel]
    have e4 : 2 * (2 ^ (m' + 1) - 1) + 1 = 2 ^ (m' + 2) - 1 := by
      rw [Nat.mul_sub_left_distrib, ← pow2_succ_eq (m' + 1), ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 16) h16),
          Nat.sub_add_eq (2 ^ (m' + 2) + 1) 1 1, Nat.add_sub_cancel]
    rw [e1, e2, e3, e4]
  rw [hconcat_sum, htail2, hshift2, hwt_m2', row000_wt_m1 (m' + 1) (Nat.le_succ_of_le hm')]
  have hwm1_prev := row000_wt_m1 m' hm'
  rw [hwt_m2, hwm1_prev] at hdrop2
  have hle3 : 2 * 2 ^ m' ≤ 20 * 3 ^ (m' - 2) := by
    have h1 : 2 ^ (m' - 2) ≤ 3 ^ (m' - 2) := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (m' - 2)
    have h2 : 2 * 2 ^ m' = 8 * 2 ^ (m' - 2) := by
      rw [← pow2_succ_eq, show m' + 1 = (m' - 2) + 3 by rw [← Nat.sub_add_comm hm', Nat.add_sub_assoc (by decide : 2 ≤ 3)],
          Nat.pow_add, Nat.mul_comm]
    rw [h2]; exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 20)) (Nat.mul_le_mul_left 20 h1)
  have hp3 : 3 ^ (m' + 1 - 2) = 3 * 3 ^ (m' - 2) := by
    rw [Nat.sub_add_comm hm', show m' - 2 + 1 = (m' - 2) + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  rw [hp3]
  rw [h2m1] at hsum hdrop2 ⊢
  rw [h2m2, ← hsum, ← Nat.add_assoc]
  exact inv000_sum_arith _ _ m' (2 ^ m') (3 ^ (m' - 2)) hm' h4 hle3 hsum hdrop2

private theorem inv000_step (m' : Nat) (hm' : 2 ≤ m') (hinv : Inv000 m') : Inv000 (m' + 1) := by
  obtain ⟨hiso, hm1, hm0, hm3, hval, hwt_m2, hsum⟩ := hinv
  have h4 : 4 ≤ 2 ^ m' := pow2_ge4 m' hm'
  have h2m1 : 2 ^ (m' + 1) = 2 * 2 ^ m' := pow2_succ_eq m'
  have h8 : 8 ≤ 2 ^ (m' + 1) := by rw [h2m1]; exact Nat.mul_le_mul_left 2 h4
  have h_m2_formula := row000_m2_formula m' hm' hm1 hm3
  have hiso' := inv000_step_iso m' hm' hiso h_m2_formula
  have hm3' : row000 (2 ^ (m' + 1) - 3) 0 = true ∧ row000 (2 ^ (m' + 1) - 3) 1 = true := by
    have hsplit : 2 ^ (m' + 1) - 3 = 2 ^ m' + (2 ^ m' - 3) := by
      rw [h2m1, Nat.two_mul, Nat.add_sub_assoc (Nat.le_trans (by decide : 3 ≤ 4) h4)]
    have hadd : 2 + (2 ^ m' - 3) = 2 ^ m' - 1 := by
      apply Nat.eq_sub_of_add_eq
      rw [Nat.add_assoc, Nat.add_comm 2, Nat.add_assoc, show 1 + 2 = 3 by rfl, Nat.sub_add_cancel (Nat.le_trans (by decide : 3 ≤ 4) h4)]
    have hlen : 2 * (2 ^ m' - 1) + 1 = 2 ^ (m' + 1) - 1 := by
      rw [Nat.mul_sub_left_distrib, ← h2m1, ← Nat.sub_add_comm (Nat.le_trans (by decide : 2 ≤ 8) h8),
          Nat.sub_add_eq (2 ^ (m' + 1) + 1) 1 1, Nat.add_sub_cancel]
    have h7 : 7 ≤ 2 ^ (m' + 1) - 1 := Nat.le_sub_of_add_le h8
    rw [hsplit]
    constructor
    · rw [row000_concat m' (2 ^ m' - 3) 0 hm' (Nat.le_sub_of_add_le h4) (Nat.le_refl _)]
      unfold concatRow; rw [hadd, hlen]
      simp only [Nat.lt_of_lt_of_le (by decide : 0 < 7) h7, ↓reduceIte, hm1 0 (Nat.lt_of_lt_of_le (by decide : 0 < 7) h7)]; rfl
    · rw [row000_concat m' (2 ^ m' - 3) 1 hm' (Nat.le_sub_of_add_le h4) (Nat.le_refl _)]
      unfold concatRow; rw [hadd, hlen]
      simp only [Nat.lt_of_lt_of_le (by decide : 1 < 7) h7, ↓reduceIte, hm1 1 (Nat.lt_of_lt_of_le (by decide : 1 < 7) h7)]; rfl
  obtain ⟨hwt_m2', hsum'⟩ := inv000_step_wt_sum m' hm' hiso hm0 hwt_m2 hsum h_m2_formula
  exact ⟨hiso', fun j _ => row000_m1 m' j hm', fun j _ => row000_m0 m' j hm', hm3',
         inv000_step_val m' hm' hm0 hval hiso', hwt_m2', hsum'⟩

private theorem m7_000_exact :
    ∃ X, IsM7 0 X ∧ ∀ m ≥ 2, coneBlacks X (2 ^ m) = 20 * 3 ^ (m - 2) - 2 ^ (m + 1) + 1 := by
  have hmain : ∀ m ≥ 2, Inv000 m := by
    intro m hm
    induction m with
    | zero => exact absurd hm (Nat.not_le.mpr (by decide))
    | succ r ih =>
      by_cases hr : r < 2
      · have hr2 : r + 1 = 2 := Nat.le_antisymm hr hm
        rw [hr2]; exact inv000_base
      · exact inv000_step r (Nat.le_of_not_lt hr) (ih (Nat.le_of_not_lt hr))
  refine ⟨rowToCone row000, rowToCone_isM7 0 row000 (by rw [row000_0]; rfl) ?_, ?_⟩
  · intro t
    have hlt : t < 2 ^ (t + 2) := Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) Nat.lt_two_pow_self
    exact (hmain (t + 2) (Nat.le_add_left 2 t)).2.2.2.2.1 t hlt
  · intro m hm
    rw [coneBlacks_rowToCone]
    exact (hmain m hm).2.2.2.2.2.2

/-- Exact closed-form cone black counts for the recursive relaxations omitting triples
`0` (`000`) and `1` (`001`). -/
theorem rule30_M7_000_and_001_closed_forms :
    (∃ X, IsM7 0 X ∧ ∀ m ≥ 2, coneBlacks X (2 ^ m) = 20 * 3 ^ (m - 2) - 2 ^ (m + 1) + 1) ∧
    (∃ X, IsM7 1 X ∧ ∀ k ≥ 1, coneBlacks X (2 ^ (k + 1)) = 4 * 3 ^ k) :=
  ⟨m7_000_exact, m7_001_exact⟩

/-! ### Five-zone seam witnesses for `b = 5` (`101`) and `b = 7` (`111`) -/

private theorem m7_101_exact :
    ∃ X, IsM7 5 X ∧ ∀ k : Nat, 2 * coneBlacks X (36 * 2 ^ k - 12) = 2931 * 3 ^ k - 2496 * 2 ^ k + 333 := by
  obtain ⟨h0, hstep, hsum⟩ := row101_spec
  refine ⟨rowToCone row101, rowToCone_isM7 5 row101 h0 hstep, fun k => ?_⟩
  rw [coneBlacks_rowToCone]
  exact hsum k

private theorem m7_111_exact :
    ∃ X, IsM7 7 X ∧ ∀ k : Nat, coneBlacks X (24 * 2 ^ k - 12) = 848 * 3 ^ k + 211 - 960 * 2 ^ k := by
  obtain ⟨h0, hstep, hsum⟩ := row111_spec
  refine ⟨rowToCone row111, rowToCone_isM7 7 row111 h0 hstep, fun k => ?_⟩
  rw [coneBlacks_rowToCone]
  exact hsum k

/-- Exact closed-form cone black counts for the five-zone periodic seam relaxations omitting
triples `5` (`101`) and `7` (`111`). -/
theorem rule30_M7_101_and_111_closed_forms :
    (∃ X, IsM7 5 X ∧ ∀ k : Nat, 2 * coneBlacks X (36 * 2 ^ k - 12) = 2931 * 3 ^ k - 2496 * 2 ^ k + 333) ∧
    (∃ X, IsM7 7 X ∧ ∀ k : Nat, coneBlacks X (24 * 2 ^ k - 12) = 848 * 3 ^ k + 211 - 960 * 2 ^ k) :=
  ⟨m7_101_exact, m7_111_exact⟩

/-! ### Unified eight-of-eight all-bits necessity theorem -/

private theorem all_T_of_dyadic (X : Nat → Int → Bool) (C : Nat)
    (h : ∀ k : Nat, coneBlacks X (2 ^ k) ≤ C * 3 ^ k) :
    ∀ T : Nat, coneBlacks X T ≤ C * 3 ^ (Nat.log2 T + 1) := by
  intro T
  by_cases hT : T = 0
  · subst hT; simp [coneBlacks]
  · have hlt : T < 2 ^ (Nat.log2 T + 1) := Nat.lt_log2_self
    exact Nat.le_trans (coneBlacks_mono X (Nat.le_of_lt hlt)) (h (Nat.log2 T + 1))

/-- For every local triple `b < 8`, the seven-rule relaxation `IsM7 b` admits a single-seed
spacetime evolution `X` satisfying `coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k` for all `k` and
`coneBlacks X T ≤ 1466 * 3 ^ (Nat.log2 T + 1)` for all `T`. -/
theorem rule30_all_eight_bits_necessity :
    ∀ b : Nat, b < 8 →
      ∃ X : Nat → Int → Bool,
        IsM7 b X ∧
        (∀ k : Nat, coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k) ∧
        (∀ T : Nat, coneBlacks X T ≤ 1466 * 3 ^ (Nat.log2 T + 1)) := by
  intro b hb
  match b, hb with
  | 0, _ =>
    obtain ⟨X, hM, hB⟩ := m7_000_exact
    have hd : ∀ k : Nat, coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k := fun k => by
      have h1 := coneBlacks_mono X (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right k 2))
      rw [hB (k + 2) (Nat.le_add_left 2 k), Nat.add_sub_cancel] at h1
      have h2 : coneBlacks X (2 ^ k) ≤ 20 * 3 ^ k + 1 := Nat.le_trans h1 (Nat.add_le_add_right (Nat.sub_le _ _) 1)
      have hp3 : 1 ≤ 3 ^ k := Nat.pow_pos (by decide : 0 < 3)
      have h3 : 20 * 3 ^ k + 1 ≤ 21 * 3 ^ k := by
        rw [show 21 * 3 ^ k = 20 * 3 ^ k + 3 ^ k by rw [Nat.succ_mul]]
        exact Nat.add_le_add_left hp3 _
      exact Nat.le_trans h2 (Nat.le_trans h3 (Nat.mul_le_mul_right _ (by decide : 21 ≤ 1466)))
    exact ⟨X, hM, hd, all_T_of_dyadic X 1466 hd⟩
  | 1, _ =>
    obtain ⟨X, hM, hB⟩ := m7_001_exact
    have hd : ∀ k : Nat, coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k := fun k => by
      have h1 := coneBlacks_mono X (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right k 2))
      rw [hB (k + 1) (Nat.succ_le_succ (Nat.zero_le k)), Nat.pow_succ 3, Nat.mul_comm (3 ^ k) 3, ← Nat.mul_assoc] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by decide : 4 * 3 ≤ 1466))
    exact ⟨X, hM, hd, all_T_of_dyadic X 1466 hd⟩
  | 2, _ =>
    obtain ⟨X, hM, hB⟩ := m7_010_exact
    have hd : ∀ k : Nat, coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k := fun k => by
      rw [hB k]; exact Nat.le_mul_of_pos_left _ (by decide)
    exact ⟨X, hM, hd, all_T_of_dyadic X 1466 hd⟩
  | 3, _ =>
    obtain ⟨X, hM, hB⟩ := m7_011_exact
    have hd : ∀ k : Nat, coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k := fun k => by
      have h1 := coneBlacks_mono X (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k))
      rw [hB (k + 1) (Nat.succ_le_succ (Nat.zero_le k)), Nat.add_sub_cancel] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by decide))
    exact ⟨X, hM, hd, all_T_of_dyadic X 1466 hd⟩
  | 4, _ =>
    obtain ⟨X, hM, hB⟩ := m7_100_exact
    have hd : ∀ k : Nat, coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k := fun k => by
      have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
      have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
      rw [hB (2 ^ k) hpos]
      exact Nat.le_trans (Nat.sub_le _ 1) (Nat.le_trans (Nat.mul_le_mul_left 2 hle) (Nat.mul_le_mul_right _ (by decide : 2 ≤ 1466)))
    exact ⟨X, hM, hd, all_T_of_dyadic X 1466 hd⟩
  | 5, _ =>
    obtain ⟨X, hM, hB⟩ := m7_101_exact
    have hd : ∀ k : Nat, coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k := fun k => by
      have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
      have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
      have h12 : 2 ^ k + 12 ≤ 36 * 2 ^ k := by
        have h1 : 12 ≤ 12 * 2 ^ k := Nat.le_mul_of_pos_right 12 hpos
        have h2 : 2 ^ k + 12 * 2 ^ k ≤ 36 * 2 ^ k := by
          rw [show 2 ^ k + 12 * 2 ^ k = 13 * 2 ^ k by rw [show (13 : Nat) = 1 + 12 by rfl, Nat.add_mul, Nat.one_mul]]
          exact Nat.mul_le_mul_right _ (by decide : 13 ≤ 36)
        exact Nat.le_trans (Nat.add_le_add_left h1 _) h2
      have h1 := coneBlacks_mono X (Nat.le_sub_of_add_le h12)
      have hsub : 2496 * 2 ^ k ≤ 2931 * 3 ^ k :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) (Nat.mul_le_mul_left _ hle)
      have h2 : 2 * coneBlacks X (2 ^ k) + 2496 * 2 ^ k ≤ 2931 * 3 ^ k + 333 := by
        have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) (2496 * 2 ^ k)
        rwa [hB k, Nat.add_right_comm, Nat.sub_add_cancel hsub] at hm
      have h3 : 2 * coneBlacks X (2 ^ k) ≤ 2 * (1466 * 3 ^ k) := by
        have h333 : 333 ≤ 2496 * 2 ^ k := Nat.le_trans (by decide) (Nat.mul_le_mul_left 2496 hpos)
        have h2931 : 2931 * 3 ^ k ≤ 2 * (1466 * 3 ^ k) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
        exact Nat.le_of_add_le_add_right (Nat.le_trans h2 (Nat.add_le_add h2931 h333))
      exact Nat.le_of_mul_le_mul_left h3 (by decide)
    exact ⟨X, hM, hd, all_T_of_dyadic X 1466 hd⟩
  | 6, _ =>
    obtain ⟨X, hM, hB⟩ := m7_110_exact
    have hd : ∀ k : Nat, coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k := fun k => by
      rw [hB k]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right _ (by decide))
    exact ⟨X, hM, hd, all_T_of_dyadic X 1466 hd⟩
  | 7, _ =>
    obtain ⟨X, hM, hB⟩ := m7_111_exact
    have hd : ∀ k : Nat, coneBlacks X (2 ^ k) ≤ 1466 * 3 ^ k := fun k => by
      have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
      have hpos3 : 1 ≤ 3 ^ k := Nat.pow_pos (by decide : 0 < 3)
      have h12 : 2 ^ k + 12 ≤ 24 * 2 ^ k := by
        have h1 : 12 ≤ 12 * 2 ^ k := Nat.le_mul_of_pos_right 12 hpos
        have h2 : 2 ^ k + 12 * 2 ^ k ≤ 24 * 2 ^ k := by
          rw [show 2 ^ k + 12 * 2 ^ k = 13 * 2 ^ k by rw [show (13 : Nat) = 1 + 12 by rfl, Nat.add_mul, Nat.one_mul]]
          exact Nat.mul_le_mul_right _ (by decide : 13 ≤ 24)
        exact Nat.le_trans (Nat.add_le_add_left h1 _) h2
      have h1 := coneBlacks_mono X (Nat.le_sub_of_add_le h12)
      rw [hB k] at h1
      have h2 : coneBlacks X (2 ^ k) ≤ 848 * 3 ^ k + 211 := Nat.le_trans h1 (Nat.sub_le _ _)
      have h3 : 848 * 3 ^ k + 211 ≤ 1059 * 3 ^ k := by
        rw [show 1059 * 3 ^ k = 848 * 3 ^ k + 211 * 3 ^ k by rw [← Nat.add_mul]]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 211 hpos3) _
      exact Nat.le_trans h2 (Nat.le_trans h3 (Nat.mul_le_mul_right _ (by decide : 1059 ≤ 1466)))
    exact ⟨X, hM, hd, all_T_of_dyadic X 1466 hd⟩

end Ruliology.CellularAutomata.Rule30AllEightBitsNecessity
