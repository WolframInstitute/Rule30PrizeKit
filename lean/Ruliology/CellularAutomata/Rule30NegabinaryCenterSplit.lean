module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30NegabinaryTripling
public import Ruliology.CellularAutomata.Rule30NegabinarySignDomination

/-!
# Center-split negabinary tripling, spatial moments, defect domination, and 3-adic splicing

`Rule30NegabinaryTripling` reads a finite Rule 30 row from its right edge in base `-2` and shows
that one step multiplies the reading by `3` and subtracts twice the base `-2` reading of the row's
`101` triples. `Rule30NegabinarySignDomination` defines these readings for every finite row
(`finiteX`, `finiteB`), proves the step identity for them (`finite_negabinary_tick_and_bounds`) and
shows that the correction eventually dominates. This module splits the readings at site `0` and
draws four consequences.

* Center split: for a row on `[-L, t]`, the west and east halves satisfy their own tripling
  identities (`west_negabinary_tripling`, `east_negabinary_tripling`), coupled only through the
  flux `seamFlux a b = bit a + 2 * (1 - bit a) * bit b` across the bond at site `0`; the east
  identity does not involve `u 2`. Together they give the one-step identity for `finiteX` and
  `finiteB` from any finite row (`center_split_global_tripling`), without assuming a leftmost
  black cell.
* Congruences modulo `3`, `9` and `27`: writing `(-2)^i = (1 - 3)^i` turns the step identity
  into congruences on every finite row. Modulo `3`, the number of black cells after one step equals
  the number of `101` triples before it (`popcount_mod_three_eq_defect_count`), with half-line
  versions (`west_popcount_mod_three`, `east_popcount_mod_three`); modulo `9` and `27` the same
  holds for the first and second spatial moments (`spatial_moment_mod_nine`,
  `spatial_moment_mod_twenty_seven`).
* `101` triples and the size of the correction: a row with a leftmost black cell has a `101`
  triple within three steps (`finite_row_101_within_three_ticks`). `finiteB` vanishes exactly when
  the row has no `101` triple (`defect_zero_iff_no_101`), and for every finite row with a black
  cell, from step `3` on, at least one of any two consecutive steps has
  `20 * |finiteX| ≤ 11 * |-2 * finiteB|` (`every_second_tick_defect_dominance`).
* Splicing: for every `k ≥ 1`, inserting isolated `1`, `11` and `101` blocks west of a finite
  row, at spacings divisible by `3^(k - 1)`, realizes every residue triple modulo `3^k` for
  `(finiteX · 0, finiteB · 0, finiteB · 1)`, without changing the row on `[-L, ∞)`
  (`bulk_splice_surjective_mod_three_pow`).

No bearing on Problems 1, 2, or 3 is claimed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NegabinaryCenterSplit

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30Diagonals Rule30FiniteDiagonals
open Rule30NegabinaryTripling Rule30NegabinarySignDomination

/-! ### Section 1: Finite sums, base `-2` powers, and pointwise identities -/

/-- `101`-triple indicator centered at `x` in row `u`. -/
def is101At (u : Int → Bool) (x : Int) : Bool :=
  Signed.hole (u (x - 1)) (u x) (u (x + 1))

/-- Integer `101`-triple indicator centered at `x` in row `u`. -/
def d101 (u : Int → Bool) (x : Int) : Int :=
  Signed.bit (is101At u x)

/-- Single-bond center-seam flux `f(a, b) = bit a + 2 * (1 - bit a) * bit b ∈ {0, 1, 2}`. -/
def seamFlux (a b : Bool) : Int :=
  Signed.bit a + 2 * (1 - Signed.bit a) * Signed.bit b

/-- Exact pointwise integer identity for one Rule 30 update. -/
private theorem rule_pointwise_int (l c r : Bool) :
    Signed.bit (rule l c r) =
      Signed.bit l + Signed.bit c + Signed.bit r -
        Signed.bit c * Signed.bit r - 2 * Signed.bit l * Signed.bit c -
        2 * Signed.bit (Signed.hole l c r) := by
  cases l <;> cases c <;> cases r <;> rfl

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Nat`. -/
private def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

private theorem sumNat_eq_list_sum (n : Nat) (f : Nat → Int) :
    sumNat n f = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp [sumNat, ih]

private theorem sumNat_zero (f : Nat → Int) : sumNat 0 f = 0 := rfl
private theorem sumNat_succ (n : Nat) (f : Nat → Int) : sumNat (n + 1) f = sumNat n f + f n := rfl

private theorem sumNat_add (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]; omega

private theorem sumNat_sub (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i - g i) = sumNat n f - sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]; omega

private theorem sumNat_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat_succ, sumNat_succ, ih, Int.mul_add]

private theorem sumNat_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_succ, sumNat_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumNat_telescope (n : Nat) (g : Nat → Int) :
    sumNat n (fun i => g (i + 1) - g i) = g n - g 0 := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat_succ, ih]; omega

private theorem sumNat_shift (n : Nat) (f : Nat → Int) :
    sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat_succ (n + 1), ih, sumNat_succ]; omega

private theorem sumNat_split (a b : Nat) (f : Nat → Int) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumNat]
  | succ b ih =>
    have : a + (b + 1) = (a + b) + 1 := by omega
    rw [this, sumNat_succ, sumNat_succ, ih]; omega

private theorem sumNat_rev (n : Nat) (f : Nat → Int) :
    sumNat n f = sumNat n (fun i => f (n - 1 - i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_succ, sumNat_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0, Int.add_comm]
    congr 1
    rw [ih]
    apply sumNat_congr; intro i hi
    have h1 : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
    rw [h1]

private theorem sumNat_zero_of_all (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → f i = 0) :
    sumNat n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat_succ, ih (fun i hi => h i (by omega)), h n (by omega)]; omega

private theorem sumNat_mod_congr (n : Nat) (m : Int) (f : Nat → Int)
    (h : ∀ i, i < n → f i % m = 0) : sumNat n f % m = 0 := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    rw [sumNat_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    rw [Int.add_emod, h1, h2]; simp

private theorem sumNat_eq_read (a : Nat → Bool) (n : Nat) :
    sumNat n (fun i => Signed.bit (a i) * (-2 : Int) ^ i) = Signed.read a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_succ, Signed.read, ih, Int.mul_comm]

private theorem negTwo_succ (k : Nat) : (-2 : Int) ^ (k + 1) = (-2) * (-2 : Int) ^ k := by
  rw [Int.pow_succ, Int.mul_comm]

private theorem evol_one_eq (u : Int → Bool) (x : Int) :
    evol u 1 x = rule (u (x - 1)) (u x) (u (x + 1)) := rfl

private theorem evol_succ_eq (u : Int → Bool) (t : Nat) (x : Int) :
    evol u (t + 1) x = rule (evol u t (x - 1)) (evol u t x) (evol u t (x + 1)) := rfl

/-! ### Section 2: Exact center-split West, East, and global negabinary tripling -/

/-- West negabinary reading `N_W(L, u) = ∑_{j=0}^{L-1} bit (u (-(j+1))) * (-2)^j`. -/
def negaW (L : Nat) (u : Int → Bool) : Int :=
  ((List.range L).map (fun j => Signed.bit (u (-((j + 1 : Nat) : Int))) * (-2 : Int) ^ j)).sum

/-- West `101`-defect reading `D_W(L, u) = ∑_{j=0}^{L-1} d101 u (-(j+1)) * (-2)^j`. -/
def defectW (L : Nat) (u : Int → Bool) : Int :=
  ((List.range L).map (fun j => d101 u (-((j + 1 : Nat) : Int)) * (-2 : Int) ^ j)).sum

/-- East negabinary reading `N_E(t, u) = ∑_{k=0}^{t-1} bit (u (k+1)) * (-2)^(t - 1 - k)`. -/
def negaE (t : Nat) (u : Int → Bool) : Int :=
  ((List.range t).map (fun k => Signed.bit (u ((k + 1 : Nat) : Int)) * (-2 : Int) ^ (t - 1 - k))).sum

/-- East `101`-defect reading `D_E(t, u) = ∑_{k=0}^{t} d101 u (k+1) * (-2)^(t - k)`. -/
def defectE (t : Nat) (u : Int → Bool) : Int :=
  ((List.range (t + 1)).map (fun k => d101 u ((k + 1 : Nat) : Int) * (-2 : Int) ^ (t - k))).sum

private def negaGlobal (L t : Nat) (u : Int → Bool) : Int :=
  negaE t u + (-2 : Int) ^ t * (Signed.bit (u 0) - 2 * negaW L u)

private def defectGlobal (L t : Nat) (u : Int → Bool) : Int :=
  defectE t u + (-2 : Int) ^ (t + 1) * d101 u 0 + (-2 : Int) ^ (t + 2) * defectW L u

private theorem negaW_eq_sumNat (L : Nat) (u : Int → Bool) :
    negaW L u = sumNat L (fun j => Signed.bit (u (-((j + 1 : Nat) : Int))) * (-2 : Int) ^ j) :=
  (sumNat_eq_list_sum _ _).symm

private theorem defectW_eq_sumNat (L : Nat) (u : Int → Bool) :
    defectW L u = sumNat L (fun j => d101 u (-((j + 1 : Nat) : Int)) * (-2 : Int) ^ j) :=
  (sumNat_eq_list_sum _ _).symm

private theorem negaE_eq_sumNat (t : Nat) (u : Int → Bool) :
    negaE t u = sumNat t (fun k => Signed.bit (u ((k + 1 : Nat) : Int)) * (-2 : Int) ^ (t - 1 - k)) :=
  (sumNat_eq_list_sum _ _).symm

private theorem defectE_eq_sumNat (t : Nat) (u : Int → Bool) :
    defectE t u = sumNat (t + 1) (fun k => d101 u ((k + 1 : Nat) : Int) * (-2 : Int) ^ (t - k)) :=
  (sumNat_eq_list_sum _ _).symm

private theorem negaW_extend (L : Nat) (u : Int → Bool)
    (h : ∀ j, L ≤ j → u (-((j + 1 : Nat) : Int)) = false) :
    negaW (L + 1) u = negaW L u := by
  rw [negaW_eq_sumNat, negaW_eq_sumNat, sumNat_succ, h L (Nat.le_refl L)]; simp [Signed.bit]

/-- For every row `u` vanishing strictly west of `-L`,
    `3 * negaW L u + 2 * negaW (L + 1) (evol u 1) + 4 * defectW (L + 1) u = seamFlux (u (-1)) (u 0)`. -/
theorem west_negabinary_tripling (L : Nat) (u : Int → Bool)
    (hL : ∀ j, L ≤ j → u (-((j + 1 : Nat) : Int)) = false) :
    3 * negaW L u + 2 * negaW (L + 1) (evol u 1) + 4 * defectW (L + 1) u =
      seamFlux (u (-1)) (u 0) := by
  let w : Int → Int := fun x => Signed.bit (u x)
  let term : Nat → Int := fun j =>
    (w (-((j + 2 : Nat) : Int)) * (2 * (-2 : Int) ^ j) +
     w (-((j + 1 : Nat) : Int)) * (2 * (-2 : Int) ^ j) +
     w (-(j : Int)) * (2 * (-2 : Int) ^ j)) +
    (w (-((j + 2 : Nat) : Int)) * w (-((j + 1 : Nat) : Int)) * ((-4) * (-2 : Int) ^ j) -
     w (-((j + 1 : Nat) : Int)) * w (-(j : Int)) * (2 * (-2 : Int) ^ j)) -
    4 * (d101 u (-((j + 1 : Nat) : Int)) * (-2 : Int) ^ j)
  have hstep : 2 * negaW (L + 1) (evol u 1) = sumNat (L + 1) term := by
    rw [negaW_eq_sumNat, ← sumNat_mul_left]
    apply sumNat_congr; intro j _
    have hpt := rule_pointwise_int
      (u (-((j + 1 : Nat) : Int) - 1)) (u (-((j + 1 : Nat) : Int))) (u (-((j + 1 : Nat) : Int) + 1))
    have e1 : -((j + 1 : Nat) : Int) - 1 = -((j + 2 : Nat) : Int) := by omega
    have e2 : -((j + 1 : Nat) : Int) + 1 = -(j : Int) := by omega
    rw [e1, e2] at hpt
    dsimp only [term, w, d101, is101At]
    rw [evol_one_eq, e1, e2, hpt]
    grind
  have hsplit : sumNat (L + 1) term =
      sumNat (L + 1) (fun j => w (-((j + 2 : Nat) : Int)) * (2 * (-2 : Int) ^ j)) +
      sumNat (L + 1) (fun j => w (-((j + 1 : Nat) : Int)) * (2 * (-2 : Int) ^ j)) +
      sumNat (L + 1) (fun j => w (-(j : Int)) * (2 * (-2 : Int) ^ j)) +
      sumNat (L + 1) (fun j => w (-((j + 2 : Nat) : Int)) * w (-((j + 1 : Nat) : Int)) * ((-4) * (-2 : Int) ^ j) -
        w (-((j + 1 : Nat) : Int)) * w (-(j : Int)) * (2 * (-2 : Int) ^ j)) -
      4 * defectW (L + 1) u := by
    dsimp only [term]
    rw [defectW_eq_sumNat, sumNat_sub, sumNat_add, sumNat_add, sumNat_add, sumNat_mul_left]
  have hlin1 : sumNat (L + 1) (fun j => w (-((j + 2 : Nat) : Int)) * (2 * (-2 : Int) ^ j)) =
      w (-1) - negaW L u := by
    have h0 : sumNat (L + 1) (fun j => w (-((j + 2 : Nat) : Int)) * (2 * (-2 : Int) ^ j)) =
        - sumNat (L + 1) (fun j => w (-((j + 2 : Nat) : Int)) * (-2 : Int) ^ (j + 1)) := by
      have hneg : ∀ n (f : Nat → Int), -sumNat n f = sumNat n (fun j => -(f j)) := by
        intro n f; induction n with
        | zero => rfl
        | succ n ih => rw [sumNat_succ, sumNat_succ]; omega
      rw [hneg]
      apply sumNat_congr; intro j _
      rw [negTwo_succ]; grind
    rw [h0]
    have hsh := sumNat_shift (L + 1) (fun j => w (-((j + 1 : Nat) : Int)) * (-2 : Int) ^ j)
    have hext : sumNat (L + 2) (fun j => w (-((j + 1 : Nat) : Int)) * (-2 : Int) ^ j) = negaW L u := by
      have h1 : sumNat (L + 2) (fun j => w (-((j + 1 : Nat) : Int)) * (-2 : Int) ^ j) = negaW (L + 2) u := (negaW_eq_sumNat _ _).symm
      rw [h1, negaW_extend (L + 1) u (fun j hj => hL j (by omega)), negaW_extend L u hL]
    rw [hext] at hsh
    have h0val : w (-((0 + 1 : Nat) : Int)) * (-2 : Int) ^ 0 = w (-1) := by simp
    rw [h0val] at hsh
    have hsh' : negaW L u = w (-1) + sumNat (L + 1) (fun j => w (-((j + 2 : Nat) : Int)) * (-2 : Int) ^ (j + 1)) := by
      simpa only [negaW_eq_sumNat] using hsh
    change -sumNat (L + 1) (fun j => w (-((j + 2 : Nat) : Int)) * (-2 : Int) ^ (j + 1)) = w (-1) - negaW L u
    omega
  have hlin2 : sumNat (L + 1) (fun j => w (-((j + 1 : Nat) : Int)) * (2 * (-2 : Int) ^ j)) = 2 * negaW L u := by
    have h1 : sumNat (L + 1) (fun j => w (-((j + 1 : Nat) : Int)) * (2 * (-2 : Int) ^ j)) = 2 * negaW (L + 1) u := by
      rw [negaW_eq_sumNat, ← sumNat_mul_left]
      apply sumNat_congr; intro j _; grind
    rw [h1, negaW_extend L u hL]
  have hlin3 : sumNat (L + 1) (fun j => w (-(j : Int)) * (2 * (-2 : Int) ^ j)) = 2 * w 0 - 4 * negaW L u := by
    rw [sumNat_shift]
    have h0val : w (-((0 : Nat) : Int)) * (2 * (-2 : Int) ^ 0) = 2 * w 0 := by
      change w 0 * (2 * 1) = 2 * w 0; omega
    rw [h0val]
    have hrest : sumNat L (fun j => w (-((j + 1 : Nat) : Int)) * (2 * (-2 : Int) ^ (j + 1))) = (-4) * negaW L u := by
      rw [negaW_eq_sumNat, ← sumNat_mul_left]
      apply sumNat_congr; intro j _
      rw [negTwo_succ]; grind
    change 2 * w 0 + sumNat L (fun j => w (-((j + 1 : Nat) : Int)) * (2 * (-2 : Int) ^ (j + 1))) = 2 * w 0 - 4 * negaW L u
    rw [hrest]; omega
  have htel : sumNat (L + 1) (fun j =>
      w (-((j + 2 : Nat) : Int)) * w (-((j + 1 : Nat) : Int)) * ((-4) * (-2 : Int) ^ j) -
      w (-((j + 1 : Nat) : Int)) * w (-(j : Int)) * (2 * (-2 : Int) ^ j)) = -(2 * w (-1) * w 0) := by
    let g : Nat → Int := fun j => w (-((j + 1 : Nat) : Int)) * w (-(j : Int)) * (2 * (-2 : Int) ^ j)
    have hcongr : sumNat (L + 1) (fun j =>
        w (-((j + 2 : Nat) : Int)) * w (-((j + 1 : Nat) : Int)) * ((-4) * (-2 : Int) ^ j) -
        w (-((j + 1 : Nat) : Int)) * w (-(j : Int)) * (2 * (-2 : Int) ^ j)) =
        sumNat (L + 1) (fun j => g (j + 1) - g j) := by
      apply sumNat_congr; intro j _
      dsimp only [g]; rw [negTwo_succ]; grind
    rw [hcongr, sumNat_telescope]
    have hgtop : g (L + 1) = 0 := by
      dsimp only [g, w]; rw [hL (L + 1) (by omega)]; simp [Signed.bit]
    have hg0 : g 0 = 2 * w (-1) * w 0 := by
      dsimp only [g]; change w (-1) * w 0 * (2 * 1) = 2 * w (-1) * w 0; grind
    rw [hgtop, hg0]; omega
  rw [hstep, hsplit, hlin1, hlin2, hlin3, htel]
  unfold seamFlux
  have hsf : Signed.bit (u (-1)) + 2 * (1 - Signed.bit (u (-1))) * Signed.bit (u 0) =
      w (-1) + 2 * w 0 - 2 * w (-1) * w 0 := by
    dsimp only [w]; cases u (-1) <;> cases u 0 <;> decide
  rw [hsf]; omega

/-- For every row `u` vanishing strictly east of `t`,
    `3 * negaE t u - negaE (t + 1) (evol u 1) - 2 * defectE t u = (-2)^t * (-seamFlux (u 0) (u 1))`
    (independent of `u 2`). -/
theorem east_negabinary_tripling (t : Nat) (u : Int → Bool)
    (hR : ∀ k, t ≤ k → u ((k + 1 : Nat) : Int) = false) :
    3 * negaE t u - negaE (t + 1) (evol u 1) - 2 * defectE t u =
      (-2 : Int) ^ t * (-seamFlux (u 0) (u 1)) := by
  let e : Nat → Int := fun k => Signed.bit (u (k : Int))
  let term : Nat → Int := fun k =>
    (e k * (-2 : Int) ^ (t - k) + e (k + 1) * (-2 : Int) ^ (t - k) + e (k + 2) * (-2 : Int) ^ (t - k)) +
    (-2 * (e k * e (k + 1) * (-2 : Int) ^ (t - k)) - e (k + 1) * e (k + 2) * (-2 : Int) ^ (t - k)) -
    2 * (d101 u ((k + 1 : Nat) : Int) * (-2 : Int) ^ (t - k))
  have hstep : negaE (t + 1) (evol u 1) = sumNat (t + 1) term := by
    rw [negaE_eq_sumNat]
    apply sumNat_congr; intro k hk
    have hsub : t + 1 - 1 - k = t - k := by omega
    rw [hsub]
    have hpt := rule_pointwise_int
      (u (((k + 1 : Nat) : Int) - 1)) (u ((k + 1 : Nat) : Int)) (u (((k + 1 : Nat) : Int) + 1))
    have e1 : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
    have e2 : ((k + 1 : Nat) : Int) + 1 = ((k + 2 : Nat) : Int) := by omega
    rw [e1, e2] at hpt
    dsimp only [term, e, d101, is101At]
    rw [evol_one_eq, e1, e2, hpt]
    grind
  have hsplit : sumNat (t + 1) term =
      sumNat (t + 1) (fun k => e k * (-2 : Int) ^ (t - k)) +
      sumNat (t + 1) (fun k => e (k + 1) * (-2 : Int) ^ (t - k)) +
      sumNat (t + 1) (fun k => e (k + 2) * (-2 : Int) ^ (t - k)) +
      sumNat (t + 1) (fun k => -2 * (e k * e (k + 1) * (-2 : Int) ^ (t - k)) -
        e (k + 1) * e (k + 2) * (-2 : Int) ^ (t - k)) -
      2 * defectE t u := by
    dsimp only [term]
    rw [defectE_eq_sumNat, sumNat_sub, sumNat_add, sumNat_add, sumNat_add, sumNat_mul_left]
  have hlin1 : sumNat (t + 1) (fun k => e k * (-2 : Int) ^ (t - k)) = e 0 * (-2 : Int) ^ t + negaE t u := by
    rw [sumNat_shift]
    have h0 : t - 0 = t := Nat.sub_zero t
    rw [h0]
    congr 1
    rw [negaE_eq_sumNat]; apply sumNat_congr; intro k _
    have hsub : t - (k + 1) = t - 1 - k := by omega
    rw [hsub]
  have hlin2 : sumNat (t + 1) (fun k => e (k + 1) * (-2 : Int) ^ (t - k)) = (-2) * negaE t u := by
    rw [sumNat_succ]
    have htop : e (t + 1) = 0 := by dsimp only [e]; rw [hR t (Nat.le_refl t)]; rfl
    rw [htop, Int.zero_mul, Int.add_zero]
    rw [negaE_eq_sumNat, ← sumNat_mul_left]
    apply sumNat_congr; intro k hk
    have hsub : t - k = (t - 1 - k) + 1 := by omega
    rw [hsub, negTwo_succ]; grind
  have hlin3 : sumNat (t + 1) (fun k => e (k + 2) * (-2 : Int) ^ (t - k)) =
      4 * negaE t u + 2 * e 1 * (-2 : Int) ^ t := by
    cases t with
    | zero =>
      rw [sumNat_succ, sumNat_zero, negaE_eq_sumNat, sumNat_zero]; dsimp only [e]
      rw [hR 1 (by omega), hR 0 (by omega)]; simp [Signed.bit]
    | succ t =>
      have htop : sumNat (t + 2) (fun k => e (k + 2) * (-2 : Int) ^ (t + 1 - k)) =
          sumNat t (fun k => e (k + 2) * (-2 : Int) ^ (t + 1 - k)) := by
        rw [sumNat_succ (t + 1), sumNat_succ t]
        have ht1 : e (t + 2) = 0 := by dsimp only [e]; rw [hR (t + 1) (by omega)]; rfl
        have ht2 : e (t + 3) = 0 := by dsimp only [e]; rw [hR (t + 2) (by omega)]; rfl
        rw [ht1, ht2]; simp
      rw [htop]
      have hne : negaE (t + 1) u = e 1 * (-2 : Int) ^ t + sumNat t (fun k => e (k + 2) * (-2 : Int) ^ (t - 1 - k)) := by
        rw [negaE_eq_sumNat, sumNat_shift]
        have h0 : t + 1 - 1 - 0 = t := by omega
        rw [h0]; congr 1; apply sumNat_congr; intro k _
        have hsub : t + 1 - 1 - (k + 1) = t - 1 - k := by omega
        rw [hsub]
      rw [hne]
      have h4 : sumNat t (fun k => e (k + 2) * (-2 : Int) ^ (t + 1 - k)) =
          4 * sumNat t (fun k => e (k + 2) * (-2 : Int) ^ (t - 1 - k)) := by
        rw [← sumNat_mul_left]; apply sumNat_congr; intro k hk
        have hsub : t + 1 - k = (t - 1 - k) + 1 + 1 := by omega
        rw [hsub, negTwo_succ, negTwo_succ]; grind
      rw [h4, negTwo_succ]; grind
  have htel : sumNat (t + 1) (fun k =>
      -2 * (e k * e (k + 1) * (-2 : Int) ^ (t - k)) - e (k + 1) * e (k + 2) * (-2 : Int) ^ (t - k)) =
      -2 * (e 0 * e 1 * (-2 : Int) ^ t) := by
    let g : Nat → Int := fun k => e k * e (k + 1) * (-2 : Int) ^ (t + 1 - k)
    have hcongr : sumNat (t + 1) (fun k =>
        -2 * (e k * e (k + 1) * (-2 : Int) ^ (t - k)) - e (k + 1) * e (k + 2) * (-2 : Int) ^ (t - k)) =
        sumNat (t + 1) (fun k => g k - g (k + 1)) := by
      apply sumNat_congr; intro k hk
      dsimp only [g]
      have hs1 : t + 1 - k = (t - k) + 1 := by omega
      have hs2 : t + 1 - (k + 1) = t - k := by omega
      rw [hs1, hs2, negTwo_succ]; grind
    have htelNeg : ∀ n (f : Nat → Int), sumNat n (fun k => f k - f (k + 1)) = f 0 - f n := by
      intro n f; induction n with
      | zero => simp [sumNat]
      | succ n ih => rw [sumNat_succ, ih]; omega
    rw [hcongr, htelNeg]
    have hgtop : g (t + 1) = 0 := by
      dsimp only [g, e]; rw [hR t (Nat.le_refl t)]; simp [Signed.bit]
    have hg0 : g 0 = -2 * (e 0 * e 1 * (-2 : Int) ^ t) := by
      dsimp only [g]; rw [Nat.sub_zero, negTwo_succ]; grind
    rw [hgtop, hg0]; omega
  rw [hstep, hsplit, hlin1, hlin2, hlin3, htel]
  unfold seamFlux
  have hsf : Signed.bit (u 0) + 2 * (1 - Signed.bit (u 0)) * Signed.bit (u 1) =
      e 0 + 2 * e 1 - 2 * e 0 * e 1 := by
    dsimp only [e]; cases u 0 <;> cases u 1 <;> decide
  rw [hsf]; grind

/-- Exact center-seam coupling identity connecting `seamFlux (u (-1)) (u 0)` and `seamFlux (u 0) (u 1)`. -/
private theorem center_seam_coupling (a b c : Bool) :
    -seamFlux b c + 3 * Signed.bit b + 2 * Signed.bit (rule a b c) + 4 * Signed.bit (Signed.hole a b c) -
      2 * seamFlux a b = 0 := by
  cases a <;> cases b <;> cases c <;> decide

private theorem center_split_global_tripling_aux (L t : Nat) (u : Int → Bool)
    (hL : ∀ j, L ≤ j → u (-((j + 1 : Nat) : Int)) = false)
    (hR : ∀ k, t ≤ k → u ((k + 1 : Nat) : Int) = false) :
    negaGlobal (L + 1) (t + 1) (evol u 1) =
      3 * negaGlobal L t u - 2 * defectGlobal (L + 1) t u := by
  have hW := west_negabinary_tripling L u hL
  have hE := east_negabinary_tripling t u hR
  have hC := center_seam_coupling (u (-1)) (u 0) (u 1)
  have hevol0 : evol u 1 0 = rule (u (-1)) (u 0) (u 1) := by
    rw [evol_one_eq]; simp
  unfold negaGlobal defectGlobal
  rw [hevol0, negTwo_succ (t + 1), negTwo_succ t]
  have hd0 : d101 u 0 = Signed.bit (Signed.hole (u (-1)) (u 0) (u 1)) := by
    unfold d101 is101At; simp
  rw [hd0]
  grind

/-! ### Section 3: Spatial-moment congruences and bridges to `finiteX` / `finiteB` -/

/-- Weighted spatial moment of `u` over `[-L, t]` indexed westward from `t`. -/
def momentGlobal (L t : Nat) (w : Nat → Int) (u : Int → Bool) : Int :=
  ((List.range (L + t + 1)).map (fun (i : Nat) => Signed.bit (u ((t : Int) - (i : Int))) * w i)).sum

/-- Weighted `101`-defect moment of `u` over `[-(L+1), t+1]` indexed westward from `t + 1`. -/
def defectMomentGlobal (L t : Nat) (w : Nat → Int) (u : Int → Bool) : Int :=
  ((List.range (L + t + 2)).map (fun (i : Nat) => d101 u ((t + 1 : Int) - (i : Int)) * w i)).sum

private theorem momentGlobal_eq_sumNat (L t : Nat) (w : Nat → Int) (u : Int → Bool) :
    momentGlobal L t w u = sumNat (L + t + 1) (fun i => Signed.bit (u ((t : Int) - (i : Int))) * w i) :=
  (sumNat_eq_list_sum _ _).symm

private theorem defectMomentGlobal_eq_sumNat (L t : Nat) (w : Nat → Int) (u : Int → Bool) :
    defectMomentGlobal L t w u = sumNat (L + t + 2) (fun i => d101 u ((t + 1 : Int) - (i : Int)) * w i) :=
  (sumNat_eq_list_sum _ _).symm

private def choose1 (i : Nat) : Int := (i : Int)

private def choose2 (i : Nat) : Int := ((i * (i - 1) / 2 : Nat) : Int)

private theorem negaGlobal_eq_momentGlobal (L t : Nat) (u : Int → Bool) :
    negaGlobal L t u = momentGlobal L t (fun i => (-2 : Int) ^ i) u := by
  unfold negaGlobal
  rw [negaE_eq_sumNat, negaW_eq_sumNat, momentGlobal_eq_sumNat]
  have hord : L + t + 1 = (t + 1) + L := by omega
  rw [hord, sumNat_split (t + 1) L, sumNat_succ t]
  have hE : sumNat t (fun k => Signed.bit (u ((k + 1 : Nat) : Int)) * (-2 : Int) ^ (t - 1 - k)) =
      sumNat t (fun i => Signed.bit (u ((t : Int) - (i : Int))) * (-2 : Int) ^ i) := by
    rw [sumNat_rev t (fun i => Signed.bit (u ((t : Int) - (i : Int))) * (-2 : Int) ^ i)]
    apply sumNat_congr; intro k hk
    have hx : (t : Int) - ((t - 1 - k : Nat) : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hx]
  have hC : Signed.bit (u ((t : Int) - (t : Int))) * (-2 : Int) ^ t = (-2 : Int) ^ t * Signed.bit (u 0) := by
    rw [Int.sub_self, Int.mul_comm]
  have hW : sumNat L (fun j => Signed.bit (u ((t : Int) - ((t + 1 + j : Nat) : Int))) * (-2 : Int) ^ (t + 1 + j)) =
      (-2 : Int) ^ t * (-2 * sumNat L (fun j => Signed.bit (u (-((j + 1 : Nat) : Int))) * (-2 : Int) ^ j)) := by
    rw [← Int.mul_assoc, ← sumNat_mul_left]
    apply sumNat_congr; intro j _
    have hx : (t : Int) - ((t + 1 + j : Nat) : Int) = -((j + 1 : Nat) : Int) := by omega
    rw [hx, Int.pow_add, negTwo_succ]; grind
  rw [hE, hC, hW]; grind

private theorem defectGlobal_eq_defectMomentGlobal (L t : Nat) (u : Int → Bool) :
    defectGlobal L t u = defectMomentGlobal L t (fun i => (-2 : Int) ^ i) u := by
  unfold defectGlobal
  rw [defectE_eq_sumNat, defectW_eq_sumNat, defectMomentGlobal_eq_sumNat]
  have hord : L + t + 2 = (t + 2) + L := by omega
  rw [hord, sumNat_split (t + 2) L, sumNat_succ (t + 1)]
  have hE : sumNat (t + 1) (fun k => d101 u ((k + 1 : Nat) : Int) * (-2 : Int) ^ (t - k)) =
      sumNat (t + 1) (fun i => d101 u ((t + 1 : Int) - (i : Int)) * (-2 : Int) ^ i) := by
    rw [sumNat_rev (t + 1) (fun i => d101 u ((t + 1 : Int) - (i : Int)) * (-2 : Int) ^ i)]
    apply sumNat_congr; intro k hk
    have hx : (t + 1 : Int) - ((t + 1 - 1 - k : Nat) : Int) = ((k + 1 : Nat) : Int) := by omega
    have hs : t + 1 - 1 - k = t - k := by omega
    rw [hx, hs]
  have hC : d101 u ((t + 1 : Int) - ((t + 1 : Nat) : Int)) * (-2 : Int) ^ (t + 1) =
      (-2 : Int) ^ (t + 1) * d101 u 0 := by
    have hz : (t + 1 : Int) - ((t + 1 : Nat) : Int) = 0 := by omega
    rw [hz, Int.mul_comm]
  have hW : sumNat L (fun j => d101 u ((t + 1 : Int) - ((t + 2 + j : Nat) : Int)) * (-2 : Int) ^ (t + 2 + j)) =
      (-2 : Int) ^ (t + 2) * sumNat L (fun j => d101 u (-((j + 1 : Nat) : Int)) * (-2 : Int) ^ j) := by
    rw [← sumNat_mul_left]
    apply sumNat_congr; intro j _
    have hx : (t + 1 : Int) - ((t + 2 + j : Nat) : Int) = -((j + 1 : Nat) : Int) := by omega
    rw [hx, Int.pow_add]; grind
  rw [hE, hC, hW]

private theorem negaGlobal_eq_finiteX (L t : Nat) (u : Int → Bool) :
    negaGlobal L t u = finiteX u (-(L : Int)) (L + t) 0 := by
  rw [negaGlobal_eq_momentGlobal, momentGlobal_eq_sumNat]
  unfold finiteX
  rw [show L + t + 2 * 0 + 1 = L + t + 1 by omega, ← sumNat_eq_read]
  apply sumNat_congr; intro i _
  unfold Rd
  have e : -(L : Int) + ((L + t : Nat) : Int) + ((0 : Nat) : Int) - (i : Int) = (t : Int) - (i : Int) := by
    omega
  rw [e]; rfl

private theorem negaGlobal_eq_finiteX_step1 (L t : Nat) (u : Int → Bool) :
    negaGlobal (L + 1) (t + 1) (evol u 1) = finiteX u (-(L : Int)) (L + t) 1 := by
  rw [negaGlobal_eq_momentGlobal, momentGlobal_eq_sumNat]
  unfold finiteX
  rw [show L + t + 2 * 1 + 1 = (L + 1) + (t + 1) + 1 by omega, ← sumNat_eq_read]
  apply sumNat_congr; intro i _
  unfold Rd
  have e : -(L : Int) + ((L + t : Nat) : Int) + ((1 : Nat) : Int) - (i : Int) = ((t + 1 : Nat) : Int) - (i : Int) := by
    omega
  rw [e]

private theorem defectGlobal_eq_finiteB (L t : Nat) (u : Int → Bool)
    (hL : ∀ x : Int, x < -(L : Int) → u x = false)
    (hR : ∀ x : Int, (t : Int) < x → u x = false) :
    defectGlobal (L + 1) t u = finiteB u (-(L : Int)) (L + t) 0 := by
  rw [defectGlobal_eq_defectMomentGlobal, defectMomentGlobal_eq_sumNat]
  unfold finiteB
  rw [show L + 1 + t + 2 = (L + t + 2 * 0 + 1) + 2 by omega, sumNat_succ, sumNat_succ]
  have hz1 : d101 u ((t + 1 : Int) - ((L + t + 2 * 0 + 1 : Nat) : Int)) = 0 := by
    unfold d101 is101At Signed.hole
    rw [hL _ (by omega)]; rfl
  have hz2 : d101 u ((t + 1 : Int) - ((L + t + 2 * 0 + 1 + 1 : Nat) : Int)) = 0 := by
    unfold d101 is101At Signed.hole
    rw [hL _ (by omega)]; rfl
  rw [hz1, hz2, Int.zero_mul, Int.zero_mul, Int.add_zero, Int.add_zero, ← sumNat_eq_read]
  apply sumNat_congr; intro i hi
  congr 1
  unfold d101 is101At Signed.mark Signed.prev Rd
  match i with
  | 0 =>
    rw [hR ((t + 1 : Int) - ((0 : Nat) : Int) + 1) (by omega)]
    simp [Signed.hole]
  | 1 =>
    rw [hR ((t + 1 : Int) - ((1 : Nat) : Int) + 1) (by omega)]
    simp [Signed.hole]
  | j + 2 =>
    have e1 : (t + 1 : Int) - ((j + 2 : Nat) : Int) - 1 =
        -(L : Int) + ((L + t : Nat) : Int) + ((0 : Nat) : Int) - ((j + 2 : Nat) : Int) := by omega
    have e3 : (t + 1 : Int) - ((j + 2 : Nat) : Int) + 1 =
        -(L : Int) + ((L + t : Nat) : Int) + ((0 : Nat) : Int) - (j : Int) := by omega
    have e2 : (t + 1 : Int) - ((j + 2 : Nat) : Int) =
        -(L : Int) + ((L + t : Nat) : Int) + ((0 : Nat) : Int) - ((j + 1 : Nat) : Int) := by omega
    rw [e1, e3, e2]; rfl

private theorem defectGlobal_eq_finiteB_step1 (L t : Nat) (u : Int → Bool)
    (hL : ∀ x : Int, x < -(L : Int) → u x = false)
    (hR : ∀ x : Int, (t : Int) < x → u x = false) :
    defectGlobal (L + 2) (t + 1) (evol u 1) = finiteB u (-(L : Int)) (L + t) 1 := by
  have hL1 : ∀ x : Int, x < -((L + 1 : Nat) : Int) → evol u 1 x = false :=
    fun x hx => evol_eq_false_left hL 1 x (by omega)
  have hR1 : ∀ x : Int, ((t + 1 : Nat) : Int) < x → evol u 1 x = false :=
    fun x hx => evol_eq_false_right (hi := (t : Int)) hR 1 x (by omega)
  have h0 := defectGlobal_eq_finiteB (L + 1) (t + 1) (evol u 1) hL1 hR1
  rw [h0]
  unfold finiteB
  rw [show L + 1 + (t + 1) + 2 * 0 + 1 = L + t + 2 * 1 + 1 by omega]
  have hfun : (fun j => Rd (evol u 1) (-((L + 1 : Nat) : Int) + (((L + 1) + (t + 1) : Nat) : Int)) j 0) =
      (fun j => Rd u (-(L : Int) + ((L + t : Nat) : Int)) j 1) := by
    funext j; unfold Rd
    change evol u 1 (-((L + 1 : Nat) : Int) + (((L + 1) + (t + 1) : Nat) : Int) + ((0 : Nat) : Int) - (j : Int)) =
      evol u 1 (-(L : Int) + ((L + t : Nat) : Int) + ((1 : Nat) : Int) - (j : Int))
    congr 1; omega
  rw [hfun]

/-- Combining `west_negabinary_tripling` and `east_negabinary_tripling` recovers the one-step
    global tripling law for `Rule30NegabinarySignDomination.finiteX` and `finiteB` on any row
    supported in `[-L, t]`. -/
theorem center_split_global_tripling (L t : Nat) (u : Int → Bool)
    (hL : ∀ x : Int, x < -(L : Int) → u x = false)
    (hR : ∀ x : Int, (t : Int) < x → u x = false) :
    finiteX u (-(L : Int)) (L + t) 1 =
      3 * finiteX u (-(L : Int)) (L + t) 0 - 2 * finiteB u (-(L : Int)) (L + t) 0 := by
  rw [← negaGlobal_eq_finiteX_step1, ← negaGlobal_eq_finiteX, ← defectGlobal_eq_finiteB L t u hL hR]
  exact center_split_global_tripling_aux L t u
    (fun j hj => hL _ (by omega)) (fun k hk => hR _ (by omega))

private theorem negTwo_mod3 (i : Nat) : ((-2 : Int) ^ i - 1) % 3 = 0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [negTwo_succ]; omega

private theorem negTwo_mod9 (i : Nat) : ((-2 : Int) ^ i - (1 - 3 * choose1 i)) % 9 = 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [negTwo_succ]
    unfold choose1 at ih ⊢
    omega

private theorem choose2_succ (i : Nat) : choose2 (i + 1) = choose2 i + choose1 i := by
  unfold choose2 choose1
  have h1 : (i + 1) * i = i * (i - 1) + 2 * i := by
    cases i with
    | zero => decide
    | succ k =>
      have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm k (k + 1)]; omega
      simpa using this
  have h2 : ((i + 1) * i) / 2 = i * (i - 1) / 2 + i := by
    rw [h1, show 2 * i = i * 2 by omega, Nat.add_mul_div_right _ _ (by omega)]
  have h3 : ((i + 1) * (i + 1 - 1) / 2) = i * (i - 1) / 2 + i := by simpa using h2
  rw [h3, Int.natCast_add]

private theorem negTwo_mod27 (i : Nat) :
    ((-2 : Int) ^ i - (1 - 3 * choose1 i + 9 * choose2 i)) % 27 = 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [negTwo_succ, choose2_succ]
    have h9 := negTwo_mod9 i
    unfold choose1 at ih h9 ⊢
    omega

private theorem momentGlobal_mod3 (a b : Nat) (v : Int → Bool) :
    (momentGlobal a b (fun i => (-2 : Int) ^ i) v - momentGlobal a b (fun _ => 1) v) % 3 = 0 := by
  rw [momentGlobal_eq_sumNat, momentGlobal_eq_sumNat, ← sumNat_sub]
  apply sumNat_mod_congr; intro i _
  have hp := negTwo_mod3 i
  cases v ((b : Int) - (i : Int)) <;> simp [Signed.bit] <;> omega

private theorem defectMomentGlobal_mod3 (a b : Nat) (v : Int → Bool) :
    (defectMomentGlobal a b (fun i => (-2 : Int) ^ i) v - defectMomentGlobal a b (fun _ => 1) v) % 3 = 0 := by
  rw [defectMomentGlobal_eq_sumNat, defectMomentGlobal_eq_sumNat, ← sumNat_sub]
  apply sumNat_mod_congr; intro i _
  have hp := negTwo_mod3 i
  unfold d101; cases is101At _ _ <;> simp [Signed.bit] <;> omega

private theorem momentGlobal_mod9 (a b : Nat) (v : Int → Bool) :
    (momentGlobal a b (fun i => (-2 : Int) ^ i) v -
      (momentGlobal a b (fun _ => 1) v - 3 * momentGlobal a b choose1 v)) % 9 = 0 := by
  rw [momentGlobal_eq_sumNat, momentGlobal_eq_sumNat, momentGlobal_eq_sumNat]
  rw [← sumNat_mul_left, ← sumNat_sub, ← sumNat_sub]
  apply sumNat_mod_congr; intro i _
  have hp := negTwo_mod9 i
  cases v ((b : Int) - (i : Int)) <;> simp [Signed.bit] <;> omega

private theorem defectMomentGlobal_mod9 (a b : Nat) (v : Int → Bool) :
    (defectMomentGlobal a b (fun i => (-2 : Int) ^ i) v -
      (defectMomentGlobal a b (fun _ => 1) v - 3 * defectMomentGlobal a b choose1 v)) % 9 = 0 := by
  rw [defectMomentGlobal_eq_sumNat, defectMomentGlobal_eq_sumNat, defectMomentGlobal_eq_sumNat]
  rw [← sumNat_mul_left, ← sumNat_sub, ← sumNat_sub]
  apply sumNat_mod_congr; intro i _
  have hp := negTwo_mod9 i
  unfold d101; cases is101At _ _ <;> simp [Signed.bit] <;> omega

private theorem momentGlobal_mod27 (a b : Nat) (v : Int → Bool) :
    (momentGlobal a b (fun i => (-2 : Int) ^ i) v -
      (momentGlobal a b (fun _ => 1) v - 3 * momentGlobal a b choose1 v + 9 * momentGlobal a b choose2 v)) % 27 = 0 := by
  rw [momentGlobal_eq_sumNat, momentGlobal_eq_sumNat, momentGlobal_eq_sumNat, momentGlobal_eq_sumNat]
  rw [← sumNat_mul_left, ← sumNat_mul_left, ← sumNat_sub, ← sumNat_add, ← sumNat_sub]
  apply sumNat_mod_congr; intro i _
  have hp := negTwo_mod27 i
  cases v ((b : Int) - (i : Int)) <;> simp [Signed.bit] <;> omega

private theorem defectMomentGlobal_mod27 (a b : Nat) (v : Int → Bool) :
    (defectMomentGlobal a b (fun i => (-2 : Int) ^ i) v -
      (defectMomentGlobal a b (fun _ => 1) v - 3 * defectMomentGlobal a b choose1 v + 9 * defectMomentGlobal a b choose2 v)) % 27 = 0 := by
  rw [defectMomentGlobal_eq_sumNat, defectMomentGlobal_eq_sumNat, defectMomentGlobal_eq_sumNat, defectMomentGlobal_eq_sumNat]
  rw [← sumNat_mul_left, ← sumNat_mul_left, ← sumNat_sub, ← sumNat_add, ← sumNat_sub]
  apply sumNat_mod_congr; intro i _
  have hp := negTwo_mod27 i
  unfold d101; cases is101At _ _ <;> simp [Signed.bit] <;> omega

/-- On every finite row `u` supported in `[-L, t]`, the popcount of `evol u 1` equals the number
    of `101` triples in `u` modulo `3`. -/
theorem popcount_mod_three_eq_defect_count (L t : Nat) (u : Int → Bool)
    (hL : ∀ j, L ≤ j → u (-((j + 1 : Nat) : Int)) = false)
    (hR : ∀ k, t ≤ k → u ((k + 1 : Nat) : Int) = false) :
    (momentGlobal (L + 1) (t + 1) (fun _ => 1) (evol u 1) -
      defectMomentGlobal (L + 1) t (fun _ => 1) u) % 3 = 0 := by
  have hG := center_split_global_tripling_aux L t u hL hR
  rw [negaGlobal_eq_momentGlobal, negaGlobal_eq_momentGlobal, defectGlobal_eq_defectMomentGlobal] at hG
  have h1 := momentGlobal_mod3 (L + 1) (t + 1) (evol u 1)
  have h2 := defectMomentGlobal_mod3 (L + 1) t u
  omega

/-- For every row `u` vanishing strictly west of `-L`,
    `popcount_W(evol u 1) ≡ #{101_W(u)} - seamFlux (u (-1)) (u 0) (mod 3)`. -/
theorem west_popcount_mod_three (L : Nat) (u : Int → Bool)
    (hL : ∀ j, L ≤ j → u (-((j + 1 : Nat) : Int)) = false) :
    (((List.range (L + 1)).map (fun j => Signed.bit (evol u 1 (-((j + 1 : Nat) : Int))))).sum -
      (((List.range (L + 1)).map (fun j => d101 u (-((j + 1 : Nat) : Int)))).sum - seamFlux (u (-1)) (u 0))) % 3 = 0 := by
  rw [← sumNat_eq_list_sum, ← sumNat_eq_list_sum]
  have hW := west_negabinary_tripling L u hL
  have hNW' : (negaW (L + 1) (evol u 1) - sumNat (L + 1) (fun j => Signed.bit (evol u 1 (-((j + 1 : Nat) : Int))))) % 3 = 0 := by
    rw [negaW_eq_sumNat, ← sumNat_sub]; apply sumNat_mod_congr; intro j _
    have hp := negTwo_mod3 j; cases evol u 1 (-((j + 1 : Nat) : Int)) <;> simp [Signed.bit] <;> omega
  have hDW : (defectW (L + 1) u - sumNat (L + 1) (fun j => d101 u (-((j + 1 : Nat) : Int)))) % 3 = 0 := by
    rw [defectW_eq_sumNat, ← sumNat_sub]; apply sumNat_mod_congr; intro j _
    have hp := negTwo_mod3 j; unfold d101; cases is101At _ _ <;> simp [Signed.bit] <;> omega
  omega

/-- For every row `u` vanishing strictly east of `t`,
    `popcount_E(evol u 1) ≡ #{101_E(u)} + seamFlux (u 0) (u 1) (mod 3)`. -/
theorem east_popcount_mod_three (t : Nat) (u : Int → Bool)
    (hR : ∀ k, t ≤ k → u ((k + 1 : Nat) : Int) = false) :
    (((List.range (t + 1)).map (fun k => Signed.bit (evol u 1 ((k + 1 : Nat) : Int)))).sum -
      (((List.range (t + 1)).map (fun k => d101 u ((k + 1 : Nat) : Int))).sum + seamFlux (u 0) (u 1))) % 3 = 0 := by
  rw [← sumNat_eq_list_sum, ← sumNat_eq_list_sum]
  have hE := east_negabinary_tripling t u hR
  have hpt := negTwo_mod3 t
  have hNE' : (negaE (t + 1) (evol u 1) - sumNat (t + 1) (fun k => Signed.bit (evol u 1 ((k + 1 : Nat) : Int)))) % 3 = 0 := by
    rw [negaE_eq_sumNat, ← sumNat_sub]; apply sumNat_mod_congr; intro k _
    have hp := negTwo_mod3 (t - k)
    have hsub : t + 1 - 1 - k = t - k := by omega
    rw [hsub]; cases evol u 1 ((k + 1 : Nat) : Int) <;> simp [Signed.bit] <;> omega
  have hDE : (defectE t u - sumNat (t + 1) (fun k => d101 u ((k + 1 : Nat) : Int))) % 3 = 0 := by
    rw [defectE_eq_sumNat, ← sumNat_sub]; apply sumNat_mod_congr; intro k _
    have hp := negTwo_mod3 (t - k); unfold d101
    cases is101At u ((k + 1 : Nat) : Int) <;> simp [Signed.bit] <;> omega
  have hpm : ((-2 : Int) ^ t * (-seamFlux (u 0) (u 1)) - (-seamFlux (u 0) (u 1))) % 3 = 0 := by
    have : (-2 : Int) ^ t * (-seamFlux (u 0) (u 1)) - (-seamFlux (u 0) (u 1)) =
        ((-2 : Int) ^ t - 1) * (-seamFlux (u 0) (u 1)) := by grind
    rw [this]
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hpt
    rw [hq, Int.mul_assoc]; omega
  omega

/-- First-moment congruence modulo `9` on every finite row `u` supported in `[-L, t]`. -/
theorem spatial_moment_mod_nine (L t : Nat) (u : Int → Bool)
    (hL : ∀ j, L ≤ j → u (-((j + 1 : Nat) : Int)) = false)
    (hR : ∀ k, t ≤ k → u ((k + 1 : Nat) : Int) = false) :
    let u' := evol u 1
    let M0 := momentGlobal L t (fun _ => 1) u
    let M0' := momentGlobal (L + 1) (t + 1) (fun _ => 1) u'
    let M1' := momentGlobal (L + 1) (t + 1) (fun i => (i : Int)) u'
    let D0 := defectMomentGlobal (L + 1) t (fun _ => 1) u
    let D1 := defectMomentGlobal (L + 1) t (fun i => (i : Int)) u
    ((M0' - 3 * M1') - (3 * M0 - 2 * D0 + 6 * D1)) % 9 = 0 := by
  have hG := center_split_global_tripling_aux L t u hL hR
  rw [negaGlobal_eq_momentGlobal, negaGlobal_eq_momentGlobal, defectGlobal_eq_defectMomentGlobal] at hG
  have h1 := momentGlobal_mod9 (L + 1) (t + 1) (evol u 1)
  have h2 := momentGlobal_mod3 L t u
  have h3 := defectMomentGlobal_mod9 (L + 1) t u
  change ((momentGlobal (L + 1) (t + 1) (fun _ => 1) (evol u 1) - 3 * momentGlobal (L + 1) (t + 1) choose1 (evol u 1)) -
    (3 * momentGlobal L t (fun _ => 1) u - 2 * defectMomentGlobal (L + 1) t (fun _ => 1) u +
      6 * defectMomentGlobal (L + 1) t choose1 u)) % 9 = 0
  omega

/-- Second-moment congruence modulo `27` on every finite row `u` supported in `[-L, t]`. -/
theorem spatial_moment_mod_twenty_seven (L t : Nat) (u : Int → Bool)
    (hL : ∀ j, L ≤ j → u (-((j + 1 : Nat) : Int)) = false)
    (hR : ∀ k, t ≤ k → u ((k + 1 : Nat) : Int) = false) :
    let u' := evol u 1
    let M0 := momentGlobal L t (fun _ => 1) u
    let M1 := momentGlobal L t (fun i => (i : Int)) u
    let M0' := momentGlobal (L + 1) (t + 1) (fun _ => 1) u'
    let M1' := momentGlobal (L + 1) (t + 1) (fun i => (i : Int)) u'
    let M2' := momentGlobal (L + 1) (t + 1) (fun i => ((i * (i - 1) / 2 : Nat) : Int)) u'
    let D0 := defectMomentGlobal (L + 1) t (fun _ => 1) u
    let D1 := defectMomentGlobal (L + 1) t (fun i => (i : Int)) u
    let D2 := defectMomentGlobal (L + 1) t (fun i => ((i * (i - 1) / 2 : Nat) : Int)) u
    ((M0' - 3 * M1' + 9 * M2') - (3 * M0 - 9 * M1 - 2 * D0 + 6 * D1 - 18 * D2)) % 27 = 0 := by
  have hG := center_split_global_tripling_aux L t u hL hR
  rw [negaGlobal_eq_momentGlobal, negaGlobal_eq_momentGlobal, defectGlobal_eq_defectMomentGlobal] at hG
  have h1 := momentGlobal_mod27 (L + 1) (t + 1) (evol u 1)
  have h2 := momentGlobal_mod9 L t u
  have h3 := defectMomentGlobal_mod27 (L + 1) t u
  change ((momentGlobal (L + 1) (t + 1) (fun _ => 1) (evol u 1) - 3 * momentGlobal (L + 1) (t + 1) choose1 (evol u 1) +
    9 * momentGlobal (L + 1) (t + 1) choose2 (evol u 1)) -
    (3 * momentGlobal L t (fun _ => 1) u - 9 * momentGlobal L t choose1 u -
      2 * defectMomentGlobal (L + 1) t (fun _ => 1) u + 6 * defectMomentGlobal (L + 1) t choose1 u -
      18 * defectMomentGlobal (L + 1) t choose2 u)) % 27 = 0
  omega

/-! ### Section 4: 3-tick `101`-creation, non-cancellation, and `20/11` defect domination -/

/-- Every configuration with leftmost black cell `lo` creates a `101` triple at offset `1` or `2`
    inside the moving left edge within at most `3` ticks. -/
theorem finite_row_101_within_three_ticks (lo : Int) (u : Int → Bool)
    (hlo : u lo = true) (hleft : ∀ p, p < lo → u p = false) :
    ∃ τ, τ ≤ 3 ∧ ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ is101At (evol u τ) (lo - (τ : Int) + (j : Int)) = true := by
  have hstep : ∀ s j : Nat, evol u (s + 1) (lo - ((s + 1 : Nat) : Int) + ((j + 2 : Nat) : Int)) =
      rule (evol u s (lo - (s : Int) + (j : Int)))
           (evol u s (lo - (s : Int) + ((j + 1 : Nat) : Int)))
           (evol u s (lo - (s : Int) + ((j + 2 : Nat) : Int))) := by
    intro s j
    rw [evol_succ_eq]
    have e1 : lo - ((s + 1 : Nat) : Int) + ((j + 2 : Nat) : Int) - 1 = lo - (s : Int) + (j : Int) := by omega
    have e2 : lo - ((s + 1 : Nat) : Int) + ((j + 2 : Nat) : Int) = lo - (s : Int) + ((j + 1 : Nat) : Int) := by omega
    have e3 : lo - (s : Int) + ((j + 1 : Nat) : Int) + 1 = lo - (s : Int) + ((j + 2 : Nat) : Int) := by omega
    rw [e1, e2, e3]
  have h11 : ∀ s, 1 ≤ s →
      evol u s (lo - (s : Int)) = true ∧ evol u s (lo - (s : Int) + 1) = true := by
    intro s hs; cases s with
    | zero => omega
    | succ s =>
      refine ⟨evol_left_edge_true hlo hleft (s + 1), ?_⟩
      rw [evol_succ_eq,
          show lo - ((s + 1 : Nat) : Int) + 1 - 1 = lo - (s : Int) - 1 by omega,
          show lo - ((s + 1 : Nat) : Int) + 1 = lo - (s : Int) by omega,
          evol_eq_false_left hleft s (lo - (s : Int) - 1) (by omega),
          evol_left_edge_true hlo hleft s]
      cases evol u s (lo - (s : Int) + 1) <;> rfl
  have h10 : evol u 1 (lo - 1) = true := (h11 1 (by omega)).1
  have h11' : evol u 1 (lo - 1 + 1) = true := (h11 1 (by omega)).2
  have h20 : evol u 2 (lo - 2) = true := (h11 2 (by omega)).1
  have h21 : evol u 2 (lo - 2 + 1) = true := (h11 2 (by omega)).2
  have h31 : evol u 3 (lo - 3 + 1) = true := (h11 3 (by omega)).2
  have h12 : evol u 1 (lo - 1 + 2) = rule true (u (lo + 1)) (u (lo + 2)) := by
    have := hstep 0 0; simpa [evol, hlo] using this
  have h13 : evol u 1 (lo - 1 + 3) = rule (u (lo + 1)) (u (lo + 2)) (u (lo + 3)) := by
    have := hstep 0 1; simpa [evol] using this
  have h11_0 : evol u 1 lo = true := by simpa using h11'
  have h22 : evol u 2 (lo - 2 + 2) = rule true true (evol u 1 (lo - 1 + 2)) := by
    have := hstep 1 0; simpa [h10, h11_0] using this
  have h23 : evol u 2 (lo - 2 + 3) = rule true (evol u 1 (lo - 1 + 2)) (evol u 1 (lo - 1 + 3)) := by
    have := hstep 1 1; simpa [h11_0] using this
  have h32 : evol u 3 (lo - 3 + 2) = rule true true (evol u 2 (lo - 2 + 2)) := by
    have := hstep 2 0; simpa [h20, h21] using this
  have h33 : evol u 3 (lo - 3 + 3) = rule true (evol u 2 (lo - 2 + 2)) (evol u 2 (lo - 2 + 3)) := by
    have := hstep 2 1; simpa [h21] using this
  have h101_at : ∀ (t : Nat) (x a b c : Int),
      x - 1 = a → x = b → x + 1 = c →
      is101At (evol u t) x = Signed.hole (evol u t a) (evol u t b) (evol u t c) := by
    intro t x a b c ha hb hc; unfold is101At; rw [ha, hb, show b + 1 = c by omega]
  cases hb1 : u (lo + 1) <;> cases hb2 : u (lo + 2) <;> cases hb3 : u (lo + 3)
  · refine ⟨3, by omega, 2, by omega, by omega, ?_⟩
    rw [h101_at 3 _ (lo - 3 + 1) (lo - 3 + 2) (lo - 3 + 3) (by omega) (by omega) (by omega),
        h31, h32, h33, h22, h23, h12, h13, hb1, hb2, hb3]; rfl
  · refine ⟨3, by omega, 2, by omega, by omega, ?_⟩
    rw [h101_at 3 _ (lo - 3 + 1) (lo - 3 + 2) (lo - 3 + 3) (by omega) (by omega) (by omega),
        h31, h32, h33, h22, h23, h12, h13, hb1, hb2, hb3]; rfl
  · refine ⟨0, by omega, 1, by omega, by omega, ?_⟩
    rw [h101_at 0 _ lo (lo + 1) (lo + 2) (by omega) (by omega) (by omega)]
    change Signed.hole (u lo) (u (lo + 1)) (u (lo + 2)) = true; rw [hlo, hb1, hb2]; rfl
  · refine ⟨0, by omega, 1, by omega, by omega, ?_⟩
    rw [h101_at 0 _ lo (lo + 1) (lo + 2) (by omega) (by omega) (by omega)]
    change Signed.hole (u lo) (u (lo + 1)) (u (lo + 2)) = true; rw [hlo, hb1, hb2]; rfl
  · refine ⟨1, by omega, 2, by omega, by omega, ?_⟩
    rw [h101_at 1 _ (lo - 1 + 1) (lo - 1 + 2) (lo - 1 + 3) (by omega) (by omega) (by omega),
        h11', h12, h13, hb1, hb2, hb3]; rfl
  · refine ⟨0, by omega, 2, by omega, by omega, ?_⟩
    rw [h101_at 0 _ (lo + 1) (lo + 2) (lo + 3) (by omega) (by omega) (by omega)]
    change Signed.hole (u (lo + 1)) (u (lo + 2)) (u (lo + 3)) = true; rw [hb1, hb2, hb3]; rfl
  · refine ⟨2, by omega, 2, by omega, by omega, ?_⟩
    rw [h101_at 2 _ (lo - 2 + 1) (lo - 2 + 2) (lo - 2 + 3) (by omega) (by omega) (by omega),
        h21, h22, h23, h12, h13, hb1, hb2, hb3]; rfl
  · refine ⟨2, by omega, 2, by omega, by omega, ?_⟩
    rw [h101_at 2 _ (lo - 2 + 1) (lo - 2 + 2) (lo - 2 + 3) (by omega) (by omega) (by omega),
        h21, h22, h23, h12, h13, hb1, hb2, hb3]; rfl

/-- Sign `(-1)^k` of `(-2)^k`. -/
private def signM2 (k : Nat) : Int := if k % 2 = 0 then 1 else -1

private theorem signM2_mul_negTwo (k : Nat) : signM2 k * (-2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [negTwo_succ, Nat.pow_succ, Int.natCast_mul]
    have hs : signM2 (k + 1) = -signM2 k := by unfold signM2; split <;> split <;> omega
    rw [hs]; grind

private theorem signM2_step (k : Nat) : signM2 (k + 1) = -signM2 k := by
  unfold signM2; split <;> split <;> omega

private theorem negabinary_signed_bounds (M n : Nat) (hn : n ≤ M + 1) (a : Nat → Bool) :
    -2 * ((2 ^ M : Nat) : Int) ≤
      3 * (signM2 M * sumNat n (fun i => Signed.bit (a i) * (-2 : Int) ^ (M - i))) ∧
    3 * (signM2 M * sumNat n (fun i => Signed.bit (a i) * (-2 : Int) ^ (M - i))) ≤
      4 * ((2 ^ M : Nat) : Int) := by
  induction n generalizing M a with
  | zero =>
    unfold sumNat; simp only [Int.mul_zero]
    have hp : (0 : Int) ≤ ((2 ^ M : Nat) : Int) := Int.natCast_nonneg _
    omega
  | succ n ih =>
    rw [sumNat_shift, Int.mul_add, Nat.sub_zero,
        ← Int.mul_assoc, Int.mul_comm (signM2 M) (Signed.bit (a 0)), Int.mul_assoc, signM2_mul_negTwo]
    cases n with
    | zero =>
      unfold sumNat; simp only [Int.mul_zero, Int.add_zero]
      have hp : (0 : Int) ≤ ((2 ^ M : Nat) : Int) := Int.natCast_nonneg _
      cases a 0 <;> simp only [Signed.bit, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.one_mul] <;> omega
    | succ r =>
      have hM : 1 ≤ M := by omega
      have hshift : signM2 M * sumNat (r + 1) (fun i => Signed.bit (a (i + 1)) * (-2 : Int) ^ (M - (i + 1))) =
          -(signM2 (M - 1) * sumNat (r + 1) (fun i => Signed.bit (a (i + 1)) * (-2 : Int) ^ (M - 1 - i))) := by
        have hMeq : M = (M - 1) + 1 := by omega
        conv => lhs; rw [hMeq, signM2_step]
        rw [Int.neg_mul]; congr 2
        apply sumNat_congr; intro i _
        have hs : (M - 1) + 1 - (i + 1) = M - 1 - i := by omega
        rw [hs]
      rw [hshift]
      obtain ⟨hlo, hhi⟩ := ih (M - 1) (by omega) (fun i => a (i + 1))
      have hp2 : ((2 ^ M : Nat) : Int) = 2 * ((2 ^ (M - 1) : Nat) : Int) := by
        have hMeq : M = (M - 1) + 1 := by omega
        conv => lhs; rw [hMeq, Nat.pow_succ, Nat.mul_comm]
        rw [Int.natCast_mul]; rfl
      rw [hp2]
      have hb : Signed.bit (a 0) = 0 ∨ Signed.bit (a 0) = 1 := by cases a 0 <;> decide
      rcases hb with hb | hb <;> rw [hb] <;> omega

/-- Left-aligned negabinary window sum `∑_{j=0}^{W-1} bit (u (L + j)) * (-2)^(topExp - j)`. -/
private def negaWindow (topExp : Nat) (L : Int) (W : Nat) (u : Int → Bool) : Int :=
  sumNat W (fun j => Signed.bit (u (L + (j : Int))) * (-2 : Int) ^ (topExp - j))

/-- Left-aligned `101`-defect window sum `∑_{j=0}^{W-1} d101 u (L + j) * (-2)^(topExp + 1 - j)`. -/
private def defectWindow (topExp : Nat) (L : Int) (W : Nat) (u : Int → Bool) : Int :=
  sumNat W (fun j => d101 u (L + (j : Int)) * (-2 : Int) ^ (topExp + 1 - j))

/-- **Leftmost-`101` bracket (`5/6 .. 4/3`).** If `j0` is the leftmost `101` index in `[L, L + W - 1]`,
    then `5 * 2^(topExp + 1 - j0) ≤ 6 * signM2 (topExp + 1 - j0) * defectWindow ≤ 8 * 2^(topExp + 1 - j0)`. -/
private theorem defectWindow_leftmost_bounds (topExp : Nat) (L : Int) (W j0 : Nat)
    (hj0 : j0 < W) (hW : W ≤ topExp + 2) (u : Int → Bool)
    (h101 : is101At u (L + (j0 : Int)) = true)
    (hleft : ∀ j : Nat, j < j0 → is101At u (L + (j : Int)) = false) :
    let M := topExp + 1 - j0
    5 * ((2 ^ M : Nat) : Int) ≤ 6 * (signM2 M * defectWindow topExp L W u) ∧
    6 * (signM2 M * defectWindow topExp L W u) ≤ 8 * ((2 ^ M : Nat) : Int) := by
  intro M
  have h101_succ : is101At u (L + ((j0 + 1 : Nat) : Int)) = false := by
    unfold is101At Signed.hole at h101 ⊢
    have e1 : L + ((j0 + 1 : Nat) : Int) - 1 = L + (j0 : Int) := by omega
    rw [e1]
    cases h0 : u (L + (j0 : Int)) <;> simp_all
  have hWsplit : defectWindow topExp L W u =
      (-2 : Int) ^ M +
      sumNat (W - (j0 + 2)) (fun i => d101 u (L + ((j0 + 2 + i : Nat) : Int)) * (-2 : Int) ^ (topExp + 1 - (j0 + 2 + i))) := by
    unfold defectWindow
    have hsplit1 : W = j0 + (W - j0) := by omega
    rw [hsplit1, sumNat_split j0 (W - j0)]
    have hpre : sumNat j0 (fun j => d101 u (L + (j : Int)) * (-2 : Int) ^ (topExp + 1 - j)) = 0 :=
      sumNat_zero_of_all j0 _ (fun j hj => by unfold d101; rw [hleft j hj]; simp [Signed.bit])
    rw [hpre, Int.zero_add]
    have hrem : W - j0 = (W - j0 - 1) + 1 := by omega
    rw [hrem, sumNat_shift]
    have hterm0 : d101 u (L + ((j0 + 0 : Nat) : Int)) * (-2 : Int) ^ (topExp + 1 - (j0 + 0)) = (-2 : Int) ^ M := by
      unfold d101; simp only [Nat.add_zero, h101, Signed.bit, ↓reduceIte, Int.one_mul]; rfl
    rw [hterm0]
    cases hrem2 : W - j0 - 1 with
    | zero =>
      have h0 : j0 + (0 + 1) - (j0 + 2) = 0 := by omega
      rw [h0]; simp [sumNat]
    | succ r =>
      have hr : j0 + (r + 1 + 1) - (j0 + 2) = r := by omega
      rw [sumNat_shift, hr]
      have hterm1 : d101 u (L + ((j0 + (0 + 1) : Nat) : Int)) * (-2 : Int) ^ (topExp + 1 - (j0 + (0 + 1))) = 0 := by
        unfold d101; rw [show j0 + (0 + 1) = j0 + 1 by omega, h101_succ]; simp [Signed.bit]
      rw [hterm1, Int.zero_add]
      congr 1; apply sumNat_congr; intro i _
      have he : j0 + (i + 1 + 1) = j0 + 2 + i := by omega
      rw [he]
  rw [hWsplit, Int.mul_add, signM2_mul_negTwo]
  cases htail : W - (j0 + 2) with
  | zero =>
    unfold sumNat; simp only [Int.mul_zero, Int.add_zero]
    have hp : (0 : Int) ≤ ((2 ^ M : Nat) : Int) := Int.natCast_nonneg _
    omega
  | succ r =>
    have hM2 : 2 ≤ M := by dsimp only [M]; omega
    have hsgn : signM2 M = signM2 (M - 2) := by
      have hMeq : M = (M - 2) + 2 := by omega
      conv => lhs; rw [hMeq, signM2_step, signM2_step, Int.neg_neg]
    have htail_eq : signM2 M * sumNat (r + 1) (fun i => d101 u (L + ((j0 + 2 + i : Nat) : Int)) * (-2 : Int) ^ (topExp + 1 - (j0 + 2 + i))) =
        signM2 (M - 2) * sumNat (r + 1) (fun i => Signed.bit (is101At u (L + ((j0 + 2 + i : Nat) : Int))) * (-2 : Int) ^ (M - 2 - i)) := by
      rw [hsgn]; congr 1; apply sumNat_congr; intro i _
      have he : topExp + 1 - (j0 + 2 + i) = M - 2 - i := by dsimp only [M]; omega
      rw [he]; rfl
    rw [htail_eq]
    obtain ⟨hlo, hhi⟩ := negabinary_signed_bounds (M - 2) (r + 1) (by dsimp only [M]; omega)
      (fun i => is101At u (L + ((j0 + 2 + i : Nat) : Int)))
    have hp4 : ((2 ^ M : Nat) : Int) = 4 * ((2 ^ (M - 2) : Nat) : Int) := by
      have hMeq : M = (M - 2) + 2 := by omega
      conv => lhs; rw [hMeq, Nat.pow_add, Nat.mul_comm]
      rw [Int.natCast_mul]; rfl
    rw [hp4]; omega

private theorem finiteX_eq_negaWindow (u : Int → Bool) (lo : Int) (S t : Nat) :
    finiteX u lo S t = negaWindow (S + 2 * t) (lo - (t : Int)) (S + 2 * t + 1) (evol u t) := by
  unfold finiteX negaWindow
  rw [← sumNat_eq_read, sumNat_rev]
  apply sumNat_congr; intro j hj
  unfold Rd
  have hx : lo + (S : Int) + (t : Int) - ((S + 2 * t + 1 - 1 - j : Nat) : Int) = lo - (t : Int) + (j : Int) := by omega
  have he : S + 2 * t + 1 - 1 - j = S + 2 * t - j := by omega
  rw [hx, he]

private theorem finiteB_eq_defectWindow (u : Int → Bool) (lo : Int) (S t : Nat)
    (hleft : ∀ p, p < lo → u p = false) (hright : ∀ p, lo + S < p → u p = false) :
    finiteB u lo S t = defectWindow (S + 2 * t) (lo - (t : Int)) (S + 2 * t + 1) (evol u t) := by
  unfold finiteB defectWindow
  rw [← sumNat_eq_read]
  have h0 : d101 (evol u t) (lo - (t : Int) + ((0 : Nat) : Int)) = 0 := by
    unfold d101 is101At Signed.hole
    rw [show lo - (t : Int) + ((0 : Nat) : Int) - 1 = lo - (t : Int) - 1 by omega,
        evol_eq_false_left hleft t _ (by omega)]; rfl
  have hW := sumNat_shift (S + 2 * t) (fun j => d101 (evol u t) (lo - (t : Int) + (j : Int)) * (-2 : Int) ^ (S + 2 * t + 1 - j))
  rw [hW, h0, Int.zero_mul, Int.zero_add]
  generalize hN : S + 2 * t = N
  cases N with
  | zero =>
    rw [sumNat_succ, sumNat_zero, Int.zero_add]
    simp [sumNat, Signed.mark, Signed.prev, Signed.hole, Signed.bit]
  | succ m =>
    rw [sumNat_shift]
    have hm0 : Signed.bit (Signed.mark (fun j => Rd u (lo + S) j t) 0) * (-2 : Int) ^ 0 = 0 := by
      simp [Signed.mark, Signed.prev, Signed.hole, Signed.bit]
    rw [hm0, Int.zero_add]
    cases m with
    | zero =>
      rw [sumNat_succ, sumNat_zero, Int.zero_add, sumNat_succ, sumNat_zero, Int.zero_add]
      have hm1 : Signed.bit (Signed.mark (fun j => Rd u (lo + S) j t) 1) * (-2 : Int) ^ 1 = 0 := by
        simp [Signed.mark, Signed.prev, Signed.hole, Signed.bit]
      have hd1 : d101 (evol u t) (lo - (t : Int) + ((0 + 1 : Nat) : Int)) = 0 := by
        unfold d101 is101At Signed.hole
        have hx : lo - (t : Int) + ((0 + 1 : Nat) : Int) + 1 = lo + (S : Int) + (t : Int) + 1 := by omega
        rw [hx, evol_eq_false_right (hi := lo + (S : Int)) hright t (lo + (S : Int) + (t : Int) + 1) (by omega)]
        simp [Signed.bit]
      rw [hm1, hd1, Int.zero_mul]
    | succ r =>
      conv => lhs; rw [sumNat_shift]
      conv => rhs; rw [sumNat_succ]
      have hm1 : Signed.bit (Signed.mark (fun j => Rd u (lo + S) j t) 1) * (-2 : Int) ^ 1 = 0 := by
        simp [Signed.mark, Signed.prev, Signed.hole, Signed.bit]
      have hdlast : d101 (evol u t) (lo - (t : Int) + ((r + 1 + 1 : Nat) : Int)) = 0 := by
        unfold d101 is101At Signed.hole
        have hx : lo - (t : Int) + ((r + 1 + 1 : Nat) : Int) + 1 = lo + (S : Int) + (t : Int) + 1 := by omega
        rw [hx, evol_eq_false_right (hi := lo + (S : Int)) hright t (lo + (S : Int) + (t : Int) + 1) (by omega)]
        simp [Signed.bit]
      rw [hm1, Int.zero_add, hdlast, Int.zero_mul, Int.add_zero]
      rw [sumNat_rev (r + 1)]
      apply sumNat_congr; intro i hi
      unfold d101 is101At Signed.mark Signed.prev Rd
      have he : r + 1 + 1 + 1 - (i + 1) = r + 1 - 1 - i + 1 + 1 := by omega
      have hx1 : lo + (S : Int) + (t : Int) - ((r + 1 - 1 - i + 1 + 1 : Nat) : Int) = lo - (t : Int) + ((i + 1 : Nat) : Int) - 1 := by omega
      have hx2 : lo + (S : Int) + (t : Int) - ((r + 1 - 1 - i + 1 : Nat) : Int) = lo - (t : Int) + ((i + 1 : Nat) : Int) := by omega
      have hx3 : lo + (S : Int) + (t : Int) - ((r + 1 - 1 - i : Nat) : Int) = lo - (t : Int) + ((i + 1 : Nat) : Int) + 1 := by omega
      rw [he]; dsimp only; rw [hx1, hx2, hx3]

/-- For every finite row supported in `[lo, lo + S]`, `finiteB u lo S t = 0` if and only if
    `evol u t` contains no `101` triple anywhere on `Int`. -/
theorem defect_zero_iff_no_101 (u : Int → Bool) (lo : Int) (S t : Nat)
    (hleft : ∀ p, p < lo → u p = false) (hright : ∀ p, lo + S < p → u p = false) :
    finiteB u lo S t = 0 ↔ ∀ x : Int, is101At (evol u t) x = false := by
  rw [finiteB_eq_defectWindow u lo S t hleft hright]
  constructor
  · intro hD0 x
    by_cases hin : lo - (t : Int) ≤ x ∧ x ≤ lo + (S : Int) + (t : Int)
    · let j : Nat := (x - (lo - (t : Int))).toNat
      have hj : j < S + 2 * t + 1 := by omega
      have hxj : lo - (t : Int) + (j : Int) = x := by omega
      rw [← hxj]
      by_cases h1 : is101At (evol u t) (lo - (t : Int) + (j : Int)) = true
      · have hex : ∀ m : Nat, (∃ k : Nat, k ≤ m ∧ is101At (evol u t) (lo - (t : Int) + (k : Int)) = true) →
            ∃ j0 : Nat, j0 ≤ m ∧ is101At (evol u t) (lo - (t : Int) + (j0 : Int)) = true ∧
              ∀ i : Nat, i < j0 → is101At (evol u t) (lo - (t : Int) + (i : Int)) = false := by
          intro m; induction m with
          | zero =>
            intro ⟨k, hk, hk1⟩
            have hk0 : k = 0 := by omega
            subst hk0; exact ⟨0, Nat.le_refl 0, hk1, fun i hi => by omega⟩
          | succ m ih =>
            intro ⟨k, hk, hk1⟩
            by_cases hprev : ∃ k' : Nat, k' ≤ m ∧ is101At (evol u t) (lo - (t : Int) + (k' : Int)) = true
            · obtain ⟨j0, hj0, h1', hl'⟩ := ih hprev
              exact ⟨j0, by omega, h1', hl'⟩
            · refine ⟨m + 1, Nat.le_refl _, ?_, ?_⟩
              · have hkeq : k = m + 1 := by
                  by_cases hlt : k ≤ m
                  · exfalso; exact hprev ⟨k, hlt, hk1⟩
                  · omega
                rwa [← hkeq]
              · intro i hi
                cases hc : is101At (evol u t) (lo - (t : Int) + (i : Int))
                · rfl
                · exfalso; exact hprev ⟨i, by omega, hc⟩
        obtain ⟨j0, hj0le, h101_0, hleft_0⟩ := hex j ⟨j, Nat.le_refl j, h1⟩
        have hb := defectWindow_leftmost_bounds (S + 2 * t) (lo - (t : Int)) (S + 2 * t + 1) j0
          (by omega) (by omega) (evol u t) h101_0 hleft_0
        dsimp only at hb; rw [hD0, Int.mul_zero] at hb
        have hp : (0 : Int) < ((2 ^ (S + 2 * t + 1 - j0) : Nat) : Int) :=
          Int.natCast_pos.mpr (Nat.pow_pos (by omega))
        omega
      · cases hc : is101At (evol u t) (lo - (t : Int) + (j : Int)) <;> simp_all
    · unfold is101At Signed.hole
      have hfar : x - 1 < lo - (t : Int) ∨ lo + (S : Int) + (t : Int) < x + 1 := by omega
      rcases hfar with hlt | hgt
      · rw [evol_eq_false_left hleft t (x - 1) (by omega)]; rfl
      · rw [evol_eq_false_right hright t (x + 1) (by omega)]; simp
  · intro hall
    unfold defectWindow
    exact sumNat_zero_of_all _ _ (fun j _ => by unfold d101; rw [hall _]; simp [Signed.bit])

private theorem left_edge_1101_every_second_tick (lo : Int) (u : Int → Bool)
    (hlo : u lo = true) (hleft : ∀ p, p < lo → u p = false) (t : Nat) (ht : 3 ≤ t) :
    (evol u t (lo - (t : Int)) = true ∧
     evol u t (lo - (t : Int) + 1) = true ∧
     evol u t (lo - (t : Int) + 2) = false ∧
     evol u t (lo - (t : Int) + 3) = true) ∨
    (evol u (t + 1) (lo - ((t + 1 : Nat) : Int)) = true ∧
     evol u (t + 1) (lo - ((t + 1 : Nat) : Int) + 1) = true ∧
     evol u (t + 1) (lo - ((t + 1 : Nat) : Int) + 2) = false ∧
     evol u (t + 1) (lo - ((t + 1 : Nat) : Int) + 3) = true) := by
  have h11 : ∀ s, 1 ≤ s →
      evol u s (lo - (s : Int)) = true ∧ evol u s (lo - (s : Int) + 1) = true := by
    intro s hs; cases s with
    | zero => omega
    | succ s =>
      refine ⟨evol_left_edge_true hlo hleft (s + 1), ?_⟩
      rw [evol_succ_eq,
          show lo - ((s + 1 : Nat) : Int) + 1 - 1 = lo - (s : Int) - 1 by omega,
          show lo - ((s + 1 : Nat) : Int) + 1 = lo - (s : Int) by omega,
          evol_eq_false_left hleft s (lo - (s : Int) - 1) (by omega),
          evol_left_edge_true hlo hleft s]
      cases evol u s (lo - (s : Int) + 1) <;> rfl
  have h110 : ∀ s, 2 ≤ s → evol u s (lo - (s : Int) + 2) = false := by
    intro s hs; cases s with
    | zero => omega
    | succ s =>
      have hp := h11 s (by omega)
      rw [evol_succ_eq,
          show lo - ((s + 1 : Nat) : Int) + 2 - 1 = lo - (s : Int) by omega,
          show lo - ((s + 1 : Nat) : Int) + 2 = lo - (s : Int) + 1 by omega,
          hp.1, hp.2]
      cases evol u s (lo - (s : Int) + 2) <;> rfl
  have hflip3 : evol u (t + 1) (lo - ((t + 1 : Nat) : Int) + 3) = !(evol u t (lo - (t : Int) + 3)) := by
    have hp := h11 t (by omega)
    have h2 := h110 t (by omega)
    rw [evol_succ_eq,
        show lo - ((t + 1 : Nat) : Int) + 3 - 1 = lo - (t : Int) + 1 by omega,
        show lo - ((t + 1 : Nat) : Int) + 3 = lo - (t : Int) + 2 by omega,
        show lo - (t : Int) + 2 + 1 = lo - (t : Int) + 3 by omega,
        hp.2, h2]
    cases evol u t (lo - (t : Int) + 3) <;> rfl
  cases h3 : evol u t (lo - (t : Int) + 3)
  · right
    refine ⟨(h11 (t + 1) (by omega)).1, (h11 (t + 1) (by omega)).2, h110 (t + 1) (by omega), ?_⟩
    rw [hflip3, h3]; rfl
  · left
    exact ⟨(h11 t (by omega)).1, (h11 t (by omega)).2, h110 t (by omega), rfl⟩

private theorem dominance_20_over_11_of_1101 (topExp : Nat) (L : Int) (W : Nat)
    (hW4 : 4 ≤ W) (hWtop : W ≤ topExp + 1) (u : Int → Bool)
    (h0 : u L = true) (h1 : u (L + 1) = true) (h2 : u (L + 2) = false) (h3 : u (L + 3) = true) :
    20 * (negaWindow topExp L W u).natAbs ≤ 11 * (-2 * defectWindow topExp L W u).natAbs := by
  have h101_2 : is101At u (L + ((2 : Nat) : Int)) = true := by
    unfold is101At Signed.hole
    rw [show L + ((2 : Nat) : Int) - 1 = L + 1 by omega,
        show L + ((2 : Nat) : Int) = L + 2 by omega,
        show L + 2 + 1 = L + 3 by omega, h1, h2, h3]; rfl
  have hleft_2 : ∀ j : Nat, j < 2 → is101At u (L + (j : Int)) = false := by
    intro j hj; unfold is101At Signed.hole
    cases j with
    | zero => rw [show L + ((0 : Nat) : Int) = L by omega, h0]; simp
    | succ j =>
      have hj0 : j = 0 := by omega
      subst hj0; rw [show L + ((1 : Nat) : Int) = L + 1 by omega, h1]; simp
  have hD := defectWindow_leftmost_bounds topExp L W 2 (by omega) (by omega) u h101_2 hleft_2
  have hD_lo : 5 * ((2 ^ (topExp - 1) : Nat) : Int) ≤ 6 * ((defectWindow topExp L W u).natAbs : Int) := by
    have hM : topExp + 1 - 2 = topExp - 1 := by omega
    rw [hM] at hD
    have habs : signM2 (topExp - 1) * defectWindow topExp L W u ≤ ((defectWindow topExp L W u).natAbs : Int) := by
      unfold signM2; split <;> omega
    omega
  have hN_bound : 24 * ((negaWindow topExp L W u).natAbs : Int) ≤ 11 * ((2 ^ topExp : Nat) : Int) := by
    unfold negaWindow
    have h4 : W = (W - 4) + 4 := by omega
    rw [h4, sumNat_shift, sumNat_shift, sumNat_shift, sumNat_shift]
    have ht0 : Signed.bit (u (L + ((0 : Nat) : Int))) * (-2 : Int) ^ (topExp - 0) = (-2 : Int) ^ topExp := by
      rw [show L + ((0 : Nat) : Int) = L by omega, h0, Nat.sub_zero]; simp [Signed.bit]
    have ht1 : Signed.bit (u (L + ((0 + 1 : Nat) : Int))) * (-2 : Int) ^ (topExp - (0 + 1)) = (-2 : Int) ^ (topExp - 1) := by
      rw [show L + ((0 + 1 : Nat) : Int) = L + 1 by omega, h1]; simp [Signed.bit]
    have ht2 : Signed.bit (u (L + ((0 + 1 + 1 : Nat) : Int))) * (-2 : Int) ^ (topExp - (0 + 1 + 1)) = 0 := by
      rw [show L + ((0 + 1 + 1 : Nat) : Int) = L + 2 by omega, h2]; simp [Signed.bit]
    have ht3 : Signed.bit (u (L + ((0 + 1 + 1 + 1 : Nat) : Int))) * (-2 : Int) ^ (topExp - (0 + 1 + 1 + 1)) = (-2 : Int) ^ (topExp - 3) := by
      rw [show L + ((0 + 1 + 1 + 1 : Nat) : Int) = L + 3 by omega, h3]; simp [Signed.bit]
    rw [ht0, ht1, ht2, ht3, Int.zero_add]
    have htop4 : 3 ≤ topExp := by omega
    have hs0 : signM2 topExp * (-2 : Int) ^ topExp = ((2 ^ topExp : Nat) : Int) := signM2_mul_negTwo topExp
    have hs1 : signM2 topExp * (-2 : Int) ^ (topExp - 1) = -((2 ^ (topExp - 1) : Nat) : Int) := by
      have : topExp = (topExp - 1) + 1 := by omega
      conv => lhs; rw [this, signM2_step]
      rw [Nat.add_sub_cancel, Int.neg_mul, signM2_mul_negTwo]
    have hs3 : signM2 topExp * (-2 : Int) ^ (topExp - 3) = -((2 ^ (topExp - 3) : Nat) : Int) := by
      have : topExp = (topExp - 3) + 3 := by omega
      conv => lhs; rw [this, signM2_step, signM2_step, signM2_step, Int.neg_neg]
      rw [Nat.add_sub_cancel, Int.neg_mul, signM2_mul_negTwo]
    have htail_bounds : -2 * ((2 ^ (topExp - 3) : Nat) : Int) ≤
        6 * (signM2 topExp * sumNat (W - 4) (fun i => Signed.bit (u (L + ((i + 1 + 1 + 1 + 1 : Nat) : Int))) *
          (-2 : Int) ^ (topExp - (i + 1 + 1 + 1 + 1)))) ∧
        6 * (signM2 topExp * sumNat (W - 4) (fun i => Signed.bit (u (L + ((i + 1 + 1 + 1 + 1 : Nat) : Int))) *
          (-2 : Int) ^ (topExp - (i + 1 + 1 + 1 + 1)))) ≤ 4 * ((2 ^ (topExp - 3) : Nat) : Int) := by
      cases hW4' : W - 4 with
      | zero =>
        unfold sumNat; simp only [Int.mul_zero]
        have hp : (0 : Int) ≤ ((2 ^ (topExp - 3) : Nat) : Int) := Int.natCast_nonneg _
        omega
      | succ r =>
        have htop4' : 4 ≤ topExp := by omega
        have hcongr : signM2 topExp * sumNat (r + 1) (fun i => Signed.bit (u (L + ((i + 1 + 1 + 1 + 1 : Nat) : Int))) *
            (-2 : Int) ^ (topExp - (i + 1 + 1 + 1 + 1))) =
            signM2 (topExp - 4) * sumNat (r + 1) (fun i => Signed.bit (u (L + ((i + 4 : Nat) : Int))) *
              (-2 : Int) ^ (topExp - 4 - i)) := by
          have hs4 : signM2 topExp = signM2 (topExp - 4) := by
            have : topExp = (topExp - 4) + 4 := by omega
            conv => lhs; rw [this, signM2_step, signM2_step, signM2_step, signM2_step, Int.neg_neg, Int.neg_neg]
          rw [hs4]; congr 1; apply sumNat_congr; intro i _
          have e1 : i + 1 + 1 + 1 + 1 = i + 4 := by omega
          have e2 : topExp - (i + 4) = topExp - 4 - i := by omega
          rw [e1, e2]
        rw [hcongr]
        obtain ⟨hlo, hhi⟩ := negabinary_signed_bounds (topExp - 4) (r + 1) (by omega)
          (fun i => u (L + ((i + 4 : Nat) : Int)))
        have hp2 : ((2 ^ (topExp - 3) : Nat) : Int) = 2 * ((2 ^ (topExp - 4) : Nat) : Int) := by
          have : topExp - 3 = (topExp - 4) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
        rw [hp2]; omega
    have hp1 : ((2 ^ topExp : Nat) : Int) = 8 * ((2 ^ (topExp - 3) : Nat) : Int) := by
      have : topExp = (topExp - 3) + 3 := by omega
      conv => lhs; rw [this, Nat.pow_add, Nat.mul_comm]
      rw [Int.natCast_mul]; rfl
    have hp2 : ((2 ^ (topExp - 1) : Nat) : Int) = 4 * ((2 ^ (topExp - 3) : Nat) : Int) := by
      have : topExp - 1 = (topExp - 3) + 2 := by omega
      conv => lhs; rw [this, Nat.pow_add, Nat.mul_comm]
      rw [Int.natCast_mul]; rfl
    have hmul : signM2 topExp * ((-2 : Int) ^ topExp + ((-2 : Int) ^ (topExp - 1) + ((-2 : Int) ^ (topExp - 3) +
        sumNat (W - 4) (fun i => Signed.bit (u (L + ((i + 1 + 1 + 1 + 1 : Nat) : Int))) *
          (-2 : Int) ^ (topExp - (i + 1 + 1 + 1 + 1)))))) =
        ((2 ^ topExp : Nat) : Int) - ((2 ^ (topExp - 1) : Nat) : Int) - ((2 ^ (topExp - 3) : Nat) : Int) +
        signM2 topExp * sumNat (W - 4) (fun i => Signed.bit (u (L + ((i + 1 + 1 + 1 + 1 : Nat) : Int))) *
          (-2 : Int) ^ (topExp - (i + 1 + 1 + 1 + 1))) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, hs0, hs1, hs3]; omega
    have hsgnAbs : ∀ z : Int, (signM2 topExp * z).natAbs = z.natAbs := by
      intro z; unfold signM2; split <;> simp
    have hres := hsgnAbs ((-2 : Int) ^ topExp + ((-2 : Int) ^ (topExp - 1) + ((-2 : Int) ^ (topExp - 3) +
      sumNat (W - 4) (fun i => Signed.bit (u (L + ((i + 1 + 1 + 1 + 1 : Nat) : Int))) *
        (-2 : Int) ^ (topExp - (i + 1 + 1 + 1 + 1))))))
    rw [← hres, hmul]; omega
  have hp2 : ((2 ^ topExp : Nat) : Int) = 2 * ((2 ^ (topExp - 1) : Nat) : Int) := by
    have : topExp = (topExp - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [Int.natCast_mul]; rfl
  have h2abs : ((-2 * defectWindow topExp L W u).natAbs : Int) = 2 * ((defectWindow topExp L W u).natAbs : Int) := by
    rw [Int.natAbs_mul]; simp [Int.natCast_mul]
  omega

/-- For every configuration supported in `[lo, lo + S]` with `u lo = true` and every `t ≥ 3`,
    at least one of ticks `t` or `t + 1` satisfies `20 * |finiteX| ≤ 11 * |-2 * finiteB|`. -/
theorem every_second_tick_defect_dominance (u : Int → Bool) (lo : Int) (S t : Nat)
    (hlo : u lo = true) (hleft : ∀ p, p < lo → u p = false)
    (hright : ∀ p, lo + S < p → u p = false) (ht : 3 ≤ t) :
    20 * (finiteX u lo S t).natAbs ≤ 11 * (-2 * finiteB u lo S t).natAbs ∨
    20 * (finiteX u lo S (t + 1)).natAbs ≤ 11 * (-2 * finiteB u lo S (t + 1)).natAbs := by
  rcases left_edge_1101_every_second_tick lo u hlo hleft t ht with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · left
    rw [finiteX_eq_negaWindow, finiteB_eq_defectWindow u lo S t hleft hright]
    exact dominance_20_over_11_of_1101 (S + 2 * t) (lo - (t : Int)) (S + 2 * t + 1)
      (by omega) (by omega) (evol u t) h0 h1 h2 h3
  · right
    rw [finiteX_eq_negaWindow, finiteB_eq_defectWindow u lo S (t + 1) hleft hright]
    exact dominance_20_over_11_of_1101 (S + 2 * (t + 1)) (lo - ((t + 1 : Nat) : Int)) (S + 2 * (t + 1) + 1)
      (by omega) (by omega) (evol u (t + 1)) h0 h1 h2 h3

/-! ### Section 5: Constructive physical all-`k` 3-adic bulk splice surjectivity -/

/-- Lifting the Exponent for `-2` modulo powers of `3`: `(-2)^(3^k) ≡ 1 (mod 3^(k + 1))`. -/
private theorem negTwo_pow_three_pow_mod (k : Nat) :
    ((-2 : Int) ^ (3 ^ k) - 1) % ((3 ^ (k + 1) : Nat) : Int) = 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    let M : Int := ((3 ^ (k + 1) : Nat) : Int)
    have hM3 : ∃ m : Int, M = 3 * m := by
      refine ⟨((3 ^ k : Nat) : Int), ?_⟩
      dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
    obtain ⟨m, hm⟩ := hM3
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero ih
    have hexp : (-2 : Int) ^ (3 ^ (k + 1)) = ((-2 : Int) ^ (3 ^ k)) ^ 3 := by
      rw [Nat.pow_succ, Int.pow_mul]
    have hval : (-2 : Int) ^ (3 ^ k) = 1 + M * q := by dsimp only [M]; omega
    rw [hexp, hval]
    have hM3eq : 3 * M = ((3 ^ (k + 2) : Nat) : Int) := by
      dsimp only [M]; rw [Nat.pow_succ 3 (k + 1), Nat.mul_comm, Int.natCast_mul]; rfl
    have hdiff : (1 + M * q) ^ 3 - 1 = (3 * M) * (q + q * (M * q) + m * q * (M * q * q)) := by
      have hcube : (1 + M * q) ^ 3 = (1 + M * q) * (1 + M * q) * (1 + M * q) := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hcube, hm]
      grind
    rw [hdiff, hM3eq, Int.mul_emod_right]

/-- Explicit multiplicative inverse `u_k = (3^k - 1) / 2` of `-2` modulo `3^k`. -/
private def invNegTwoModThreePow (k : Nat) : Int := (((3 ^ k - 1) / 2 : Nat) : Int)

private theorem negTwo_mul_invNegTwoModThreePow (k : Nat) :
    ((-2) * invNegTwoModThreePow k - 1) % ((3 ^ k : Nat) : Int) = 0 := by
  have hodd : 3 ^ k % 2 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have hpos : 1 ≤ 3 ^ k := Nat.pow_pos (by omega)
  unfold invNegTwoModThreePow
  have h2 : (-2) * (((3 ^ k - 1) / 2 : Nat) : Int) - 1 = -((3 ^ k : Nat) : Int) := by omega
  rw [h2]; simp

private def gadget1 (d : Int) : Bool := decide (d = 0)
private def gadget11 (d : Int) : Bool := decide (d = 0 ∨ d = 1)
private def gadget101 (d : Int) : Bool := decide (d = -1 ∨ d = 1)

private def spliceAt (w g : Int → Bool) (x0 : Int) (x : Int) : Bool :=
  w x || g (x - x0)

private theorem spliceAt_eval_and_101 (w g : Int → Bool) (B B' t : Nat)
    (hB : ∀ x : Int, x < -(B : Int) → w x = false)
    (hg : ∀ d : Int, (d < -1 ∨ 1 < d) → g d = false)
    (hsep : B + 6 ≤ B') :
    let x0 : Int := -(B' : Int)
    let v := spliceAt w g x0
    (∀ x : Int, x < -((B' + 1 : Nat) : Int) → v x = false) ∧
    (∀ x : Int, -(B : Int) ≤ x → v x = w x) ∧
    (∀ x : Int, (t : Int) < x → w x = false → v x = false) ∧
    (∀ x : Int, -(B : Int) - 2 ≤ x →
      is101At v x = is101At w x ∧ is101At (evol v 1) x = is101At (evol w 1) x) ∧
    (∀ x : Int, x < -(B : Int) - 2 →
      is101At v x = is101At g (x - x0) ∧ is101At (evol v 1) x = is101At (evol g 1) (x - x0)) := by
  intro x0 v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    unfold v spliceAt
    rw [hB x (by omega), hg (x - x0) (Or.inl (by omega))]; rfl
  · intro x hx
    unfold v spliceAt
    rw [hg (x - x0) (Or.inr (by omega))]; simp
  · intro x hx hw
    unfold v spliceAt
    rw [hw, hg (x - x0) (Or.inr (by omega))]; rfl
  · intro x hx
    have hag : ∀ y : Int, x - 2 ≤ y → v y = w y := by
      intro y hy; unfold v spliceAt
      rw [hg (y - x0) (Or.inr (by omega))]; simp
    constructor
    · unfold is101At; rw [hag (x - 1) (by omega), hag x (by omega), hag (x + 1) (by omega)]
    · unfold is101At; simp only [evol_one_eq]
      rw [hag (x - 1 - 1) (by omega), hag (x - 1) (by omega), hag (x - 1 + 1) (by omega),
          hag x (by omega), hag (x + 1) (by omega), hag (x + 1 - 1) (by omega), hag (x + 1 + 1) (by omega)]
  · intro x hx
    have hag : ∀ y : Int, y ≤ x + 2 → v y = g (y - x0) := by
      intro y hy; unfold v spliceAt
      rw [hB y (by omega)]; rfl
    constructor
    · unfold is101At
      rw [hag (x - 1) (by omega), hag x (by omega), hag (x + 1) (by omega),
          show x - 1 - x0 = x - x0 - 1 by omega, show x + 1 - x0 = x - x0 + 1 by omega]
    · unfold is101At; simp only [evol_one_eq]
      rw [hag (x - 1 - 1) (by omega), hag (x - 1) (by omega), hag (x - 1 + 1) (by omega),
          hag x (by omega), hag (x + 1) (by omega), hag (x + 1 - 1) (by omega), hag (x + 1 + 1) (by omega),
          show x - 1 - 1 - x0 = x - x0 - 1 - 1 by omega,
          show x - 1 - x0 = x - x0 - 1 by omega,
          show x - 1 + 1 - x0 = x - x0 - 1 + 1 by omega,
          show x + 1 - 1 - x0 = x - x0 + 1 - 1 by omega,
          show x + 1 - x0 = x - x0 + 1 by omega,
          show x + 1 + 1 - x0 = x - x0 + 1 + 1 by omega]

private theorem spliceAt_deltas (w g : Int → Bool) (B B' t : Nat)
    (hB : ∀ x : Int, x < -(B : Int) → w x = false)
    (hg : ∀ d : Int, (d < -1 ∨ 1 < d) → g d = false)
    (hsep : B + 6 ≤ B') :
    let x0 : Int := -(B' : Int)
    let v := spliceAt w g x0
    let m : Nat := t + B'
    negaGlobal (B' + 1) t v =
      negaGlobal B t w +
        Signed.bit (g (-1)) * (-2 : Int) ^ (m + 1) +
        Signed.bit (g 0) * (-2 : Int) ^ m +
        Signed.bit (g 1) * (-2 : Int) ^ (m - 1) ∧
    defectGlobal (B' + 2) t v =
      defectGlobal (B + 1) t w +
        sumNat 5 (fun j => d101 g ((j : Int) - 2) * (-2 : Int) ^ (m + 3 - j)) ∧
    defectGlobal (B' + 3) (t + 1) (evol v 1) =
      defectGlobal (B + 2) (t + 1) (evol w 1) +
        sumNat 7 (fun j => d101 (evol g 1) ((j : Int) - 3) * (-2 : Int) ^ (m + 5 - j)) := by
  intro x0 v m
  obtain ⟨_, hright_eq, _, h101_right, h101_left⟩ := spliceAt_eval_and_101 w g B B' t hB hg hsep
  refine ⟨?_, ?_, ?_⟩
  · rw [negaGlobal_eq_momentGlobal, negaGlobal_eq_momentGlobal]
    rw [momentGlobal_eq_sumNat, momentGlobal_eq_sumNat]
    have hsplit1 : B' + 1 + t + 1 = (B + t + 1) + (B' - B + 1) := by omega
    rw [hsplit1, sumNat_split]
    have hfirst : sumNat (B + t + 1) (fun i => Signed.bit (v ((t : Int) - (i : Int))) * (-2 : Int) ^ i) =
        sumNat (B + t + 1) (fun i => Signed.bit (w ((t : Int) - (i : Int))) * (-2 : Int) ^ i) :=
      sumNat_congr _ _ _ (fun i hi => by dsimp only [v]; rw [hright_eq _ (by omega)])
    rw [hfirst]
    have hlen : B' - B + 1 = (B' - B - 2) + 3 := by omega
    have htail : sumNat (B' - B + 1) (fun j => Signed.bit (v ((t : Int) - ((B + t + 1 + j : Nat) : Int))) * (-2 : Int) ^ (B + t + 1 + j)) =
        Signed.bit (g (-1)) * (-2 : Int) ^ (m + 1) +
        Signed.bit (g 0) * (-2 : Int) ^ m +
        Signed.bit (g 1) * (-2 : Int) ^ (m - 1) := by
      rw [hlen, sumNat_split]
      have hmid : sumNat (B' - B - 2) (fun j => Signed.bit (v ((t : Int) - ((B + t + 1 + j : Nat) : Int))) * (-2 : Int) ^ (B + t + 1 + j)) = 0 := by
        apply sumNat_zero_of_all; intro j hj
        have hv0 : v ((t : Int) - ((B + t + 1 + j : Nat) : Int)) = false := by
          unfold v spliceAt
          rw [hB _ (by omega), hg _ (Or.inr (by dsimp only [x0]; omega))]; rfl
        rw [hv0]; simp [Signed.bit]
      rw [hmid, Int.zero_add, sumNat_succ, sumNat_succ, sumNat_succ, sumNat_zero, Int.zero_add]
      have hx_p1 : v ((t : Int) - ((B + t + 1 + (B' - B - 2 + 0) : Nat) : Int)) = g 1 := by
        unfold v spliceAt; rw [hB _ (by omega), show (t : Int) - ((B + t + 1 + (B' - B - 2 + 0) : Nat) : Int) - x0 = 1 by dsimp only [x0]; omega]; rfl
      have hx_0 : v ((t : Int) - ((B + t + 1 + (B' - B - 2 + 1) : Nat) : Int)) = g 0 := by
        unfold v spliceAt; rw [hB _ (by omega), show (t : Int) - ((B + t + 1 + (B' - B - 2 + 1) : Nat) : Int) - x0 = 0 by dsimp only [x0]; omega]; rfl
      have hx_m1 : v ((t : Int) - ((B + t + 1 + (B' - B - 2 + 2) : Nat) : Int)) = g (-1) := by
        unfold v spliceAt; rw [hB _ (by omega), show (t : Int) - ((B + t + 1 + (B' - B - 2 + 2) : Nat) : Int) - x0 = -1 by dsimp only [x0]; omega]; rfl
      have he1 : B + t + 1 + (B' - B - 2 + 0) = m - 1 := by dsimp only [m]; omega
      have he0 : B + t + 1 + (B' - B - 2 + 1) = m := by dsimp only [m]; omega
      have hem1 : B + t + 1 + (B' - B - 2 + 2) = m + 1 := by dsimp only [m]; omega
      rw [hx_p1, hx_0, hx_m1, he1, he0, hem1]; omega
    rw [htail]; omega
  · rw [defectGlobal_eq_defectMomentGlobal, defectGlobal_eq_defectMomentGlobal]
    rw [defectMomentGlobal_eq_sumNat, defectMomentGlobal_eq_sumNat]
    have hsplit1 : B' + 2 + t + 2 = (B + 1 + t + 2) + (B' - B + 1) := by omega
    rw [hsplit1, sumNat_split]
    have hfirst : sumNat (B + 1 + t + 2) (fun i => d101 v ((t + 1 : Int) - (i : Int)) * (-2 : Int) ^ i) =
        sumNat (B + 1 + t + 2) (fun i => d101 w ((t + 1 : Int) - (i : Int)) * (-2 : Int) ^ i) := by
      apply sumNat_congr; intro i hi
      unfold d101; dsimp only [v]; rw [(h101_right _ (by omega)).1]
    rw [hfirst]; congr 1
    have hlen : B' - B + 1 = (B' - B - 4) + 5 := by omega
    rw [hlen, sumNat_split]
    have hmid : sumNat (B' - B - 4) (fun j => d101 v ((t + 1 : Int) - ((B + 1 + t + 2 + j : Nat) : Int)) * (-2 : Int) ^ (B + 1 + t + 2 + j)) = 0 := by
      apply sumNat_zero_of_all; intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        unfold d101; dsimp only [v]; rw [(h101_right _ (by omega)).1]
        unfold is101At Signed.hole
        rw [hB _ (by omega)]; simp [Signed.bit]
      · unfold d101; dsimp only [v]; rw [(h101_left _ (by omega)).1]
        unfold is101At Signed.hole
        rw [hg _ (Or.inr (by omega))]; simp [Signed.bit]
    rw [hmid, Int.zero_add]
    rw [sumNat_rev 5]
    apply sumNat_congr; intro j hj
    unfold d101; dsimp only [v]; rw [(h101_left _ (by omega)).1]
    have hd : (t + 1 : Int) - ((B + 1 + t + 2 + (B' - B - 4 + (5 - 1 - j)) : Nat) : Int) - x0 = (j : Int) - 2 := by dsimp only [x0]; omega
    have he : B + 1 + t + 2 + (B' - B - 4 + (5 - 1 - j)) = m + 3 - j := by dsimp only [m]; omega
    rw [hd, he]
  · rw [defectGlobal_eq_defectMomentGlobal, defectGlobal_eq_defectMomentGlobal]
    rw [defectMomentGlobal_eq_sumNat, defectMomentGlobal_eq_sumNat]
    have hsplit1 : B' + 3 + (t + 1) + 2 = (B + 2 + (t + 1) + 2) + (B' - B + 1) := by omega
    rw [hsplit1, sumNat_split]
    have hfirst : sumNat (B + 2 + (t + 1) + 2) (fun i => d101 (evol v 1) (((t + 1 : Nat) + 1 : Int) - (i : Int)) * (-2 : Int) ^ i) =
        sumNat (B + 2 + (t + 1) + 2) (fun i => d101 (evol w 1) (((t + 1 : Nat) + 1 : Int) - (i : Int)) * (-2 : Int) ^ i) := by
      apply sumNat_congr; intro i hi
      unfold d101; dsimp only [v]; rw [(h101_right _ (by omega)).2]
    rw [hfirst]; congr 1
    have hlen : B' - B + 1 = (B' - B - 6) + 7 := by omega
    rw [hlen, sumNat_split]
    have hmid : sumNat (B' - B - 6) (fun j => d101 (evol v 1) (((t + 1 : Nat) + 1 : Int) - ((B + 2 + (t + 1) + 2 + j : Nat) : Int)) * (-2 : Int) ^ (B + 2 + (t + 1) + 2 + j)) = 0 := by
      apply sumNat_zero_of_all; intro j hj
      unfold d101; dsimp only [v]; rw [(h101_left _ (by omega)).2]
      unfold is101At Signed.hole; simp only [evol_one_eq]
      rw [hg _ (Or.inr (by omega)), hg _ (Or.inr (by omega)), hg _ (Or.inr (by omega))]
      simp [rule, Signed.bit]
    rw [hmid, Int.zero_add]
    rw [sumNat_rev 7]
    apply sumNat_congr; intro j hj
    unfold d101; dsimp only [v]; rw [(h101_left _ (by omega)).2]
    have hd : ((t + 1 : Nat) + 1 : Int) - ((B + 2 + (t + 1) + 2 + (B' - B - 6 + (7 - 1 - j)) : Nat) : Int) - x0 = (j : Int) - 3 := by dsimp only [x0]; omega
    have he : B + 2 + (t + 1) + 2 + (B' - B - 6 + (7 - 1 - j)) = m + 5 - j := by dsimp only [m]; omega
    rw [hd, he]

private theorem negTwo_mod_of_dvd (k m : Nat) (hk : 1 ≤ k) (hdvd : 3 ^ (k - 1) ∣ m) :
    ((-2 : Int) ^ m - 1) % ((3 ^ k : Nat) : Int) = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hbase : ((-2 : Int) ^ (3 ^ (k - 1)) - 1) % ((3 ^ k : Nat) : Int) = 0 := by
    have h := negTwo_pow_three_pow_mod (k - 1)
    rwa [show k - 1 + 1 = k by omega] at h
  rw [Int.pow_mul]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Int.pow_succ]
    obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero ih
    obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hbase
    have hdiff : ((-2 : Int) ^ (3 ^ (k - 1))) ^ q * (-2 : Int) ^ (3 ^ (k - 1)) - 1 =
        ((3 ^ k : Nat) : Int) * (a * (-2 : Int) ^ (3 ^ (k - 1)) + b) := by
      have h1 : ((-2 : Int) ^ (3 ^ (k - 1))) ^ q = 1 + ((3 ^ k : Nat) : Int) * a := by omega
      have h2 : (-2 : Int) ^ (3 ^ (k - 1)) = 1 + ((3 ^ k : Nat) : Int) * b := by omega
      rw [h1]; grind
    rw [hdiff, Int.mul_emod_right]

private theorem mod_mul_eq_zero {M a b : Int} (ha : a % M = 0) : (a * b) % M = 0 := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero ha
  rw [hq, Int.mul_assoc, Int.mul_emod_right]

private theorem mod_add_eq_zero {M x y : Int} (hx : x % M = 0) (hy : y % M = 0) :
    (x + y) % M = 0 := by
  rw [Int.add_emod, hx, hy]; simp

private theorem splice_many_gadgets (k : Nat) (g : Int → Bool)
    (hg : ∀ d : Int, (d < -1 ∨ 1 < d) → g d = false)
    (dN dD0 dD1 : Int)
    (hstepMod : ∀ m : Nat, 6 ≤ m → 3 ^ (k - 1) ∣ m →
      let M : Int := ((3 ^ k : Nat) : Int)
      (Signed.bit (g (-1)) * (-2 : Int) ^ (m + 1) + Signed.bit (g 0) * (-2 : Int) ^ m +
        Signed.bit (g 1) * (-2 : Int) ^ (m - 1) - dN) % M = 0 ∧
      (sumNat 5 (fun j => d101 g ((j : Int) - 2) * (-2 : Int) ^ (m + 3 - j)) - dD0) % M = 0 ∧
      (sumNat 7 (fun j => d101 (evol g 1) ((j : Int) - 3) * (-2 : Int) ^ (m + 5 - j)) - dD1) % M = 0)
    (c B t : Nat) (w : Int → Bool)
    (hB : ∀ x : Int, x < -(B : Int) → w x = false)
    (hR : ∀ x : Int, (t : Int) < x → w x = false) :
    ∃ (B' : Nat) (v : Int → Bool), B ≤ B' ∧
      (∀ x : Int, x < -(B' : Int) → v x = false) ∧
      (∀ x : Int, (t : Int) < x → v x = false) ∧
      (∀ x : Int, -(B : Int) ≤ x → v x = w x) ∧
      let M : Int := ((3 ^ k : Nat) : Int)
      (negaGlobal B' t v - (negaGlobal B t w + (c : Int) * dN)) % M = 0 ∧
      (defectGlobal (B' + 1) t v - (defectGlobal (B + 1) t w + (c : Int) * dD0)) % M = 0 ∧
      (defectGlobal (B' + 2) (t + 1) (evol v 1) - (defectGlobal (B + 2) (t + 1) (evol w 1) + (c : Int) * dD1)) % M = 0 := by
  induction c generalizing B w with
  | zero =>
    exact ⟨B, w, Nat.le_refl B, hB, hR, fun _ _ => rfl, by simp, by simp, by simp⟩
  | succ c ih =>
    let P : Nat := 3 ^ (k - 1)
    have hPpos : 0 < P := Nat.pow_pos (by omega)
    let B1 : Nat := B + 6 + (P - (t + B + 6) % P)
    have hsep : B + 6 ≤ B1 := by omega
    have hdvd : P ∣ (t + B1) := by
      have hmod : (t + B1) % P = 0 := by
        dsimp only [B1]
        have hlt : (t + B + 6) % P < P := Nat.mod_lt _ hPpos
        have heq : t + (B + 6 + (P - (t + B + 6) % P)) = (t + B + 6) + (P - (t + B + 6) % P) := by omega
        rw [heq]
        have hdiv := Nat.div_add_mod (t + B + 6) P
        have hmul : (t + B + 6) + (P - (t + B + 6) % P) = P * ((t + B + 6) / P + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hmul, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero hmod
    let v1 := spliceAt w g (-(B1 : Int))
    obtain ⟨hv1L, hv1Eq, hv1R, _, _⟩ := spliceAt_eval_and_101 w g B B1 t hB hg hsep
    obtain ⟨hdN, hdD0, hdD1⟩ := spliceAt_deltas w g B B1 t hB hg hsep
    obtain ⟨hmN, hmD0, hmD1⟩ := hstepMod (t + B1) (by omega) hdvd
    obtain ⟨B2, v2, hB12, hv2L, hv2R, hv2Eq, hN2, hD02, hD12⟩ :=
      ih (B1 + 1) v1 hv1L (fun x hx => hv1R x hx (hR x hx))
    refine ⟨B2, v2, by omega, hv2L, hv2R, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hv2Eq x (by omega)]; dsimp only [v1]; rw [hv1Eq x hx]
    · have hcast : ((c + 1 : Nat) : Int) * dN = (c : Int) * dN + dN := by
        rw [Int.natCast_add, Int.add_mul]; simp
      rw [hcast]
      have hsub : negaGlobal B2 t v2 - (negaGlobal B t w + ((c : Int) * dN + dN)) =
          (negaGlobal B2 t v2 - (negaGlobal (B1 + 1) t v1 + (c : Int) * dN)) +
          ((negaGlobal (B1 + 1) t v1 - negaGlobal B t w) - dN) := by omega
      rw [hsub]
      apply mod_add_eq_zero hN2
      dsimp only [v1] at hdN ⊢; rw [hdN]
      have hclean : negaGlobal B t w + Signed.bit (g (-1)) * (-2 : Int) ^ (t + B1 + 1) +
          Signed.bit (g 0) * (-2 : Int) ^ (t + B1) + Signed.bit (g 1) * (-2 : Int) ^ (t + B1 - 1) -
          negaGlobal B t w - dN =
          Signed.bit (g (-1)) * (-2 : Int) ^ (t + B1 + 1) + Signed.bit (g 0) * (-2 : Int) ^ (t + B1) +
          Signed.bit (g 1) * (-2 : Int) ^ (t + B1 - 1) - dN := by omega
      rw [hclean]; exact hmN
    · have hcast : ((c + 1 : Nat) : Int) * dD0 = (c : Int) * dD0 + dD0 := by
        rw [Int.natCast_add, Int.add_mul]; simp
      rw [hcast]
      have hsub : defectGlobal (B2 + 1) t v2 - (defectGlobal (B + 1) t w + ((c : Int) * dD0 + dD0)) =
          (defectGlobal (B2 + 1) t v2 - (defectGlobal (B1 + 1 + 1) t v1 + (c : Int) * dD0)) +
          ((defectGlobal (B1 + 2) t v1 - defectGlobal (B + 1) t w) - dD0) := by
        rw [show B1 + 1 + 1 = B1 + 2 by omega]; omega
      rw [hsub]
      apply mod_add_eq_zero hD02
      dsimp only [v1] at hdD0 ⊢; rw [hdD0]
      have hclean : defectGlobal (B + 1) t w +
          sumNat 5 (fun j => d101 g ((j : Int) - 2) * (-2 : Int) ^ (t + B1 + 3 - j)) -
          defectGlobal (B + 1) t w - dD0 =
          sumNat 5 (fun j => d101 g ((j : Int) - 2) * (-2 : Int) ^ (t + B1 + 3 - j)) - dD0 := by omega
      rw [hclean]; exact hmD0
    · have hcast : ((c + 1 : Nat) : Int) * dD1 = (c : Int) * dD1 + dD1 := by
        rw [Int.natCast_add, Int.add_mul]; simp
      rw [hcast]
      have hsub : defectGlobal (B2 + 2) (t + 1) (evol v2 1) -
            (defectGlobal (B + 2) (t + 1) (evol w 1) + ((c : Int) * dD1 + dD1)) =
          (defectGlobal (B2 + 2) (t + 1) (evol v2 1) -
            (defectGlobal (B1 + 1 + 2) (t + 1) (evol v1 1) + (c : Int) * dD1)) +
          ((defectGlobal (B1 + 3) (t + 1) (evol v1 1) - defectGlobal (B + 2) (t + 1) (evol w 1)) - dD1) := by
        rw [show B1 + 1 + 2 = B1 + 3 by omega]; omega
      rw [hsub]
      apply mod_add_eq_zero hD12
      dsimp only [v1] at hdD1 ⊢; rw [hdD1]
      have hclean : defectGlobal (B + 2) (t + 1) (evol w 1) +
          sumNat 7 (fun j => d101 (evol g 1) ((j : Int) - 3) * (-2 : Int) ^ (t + B1 + 5 - j)) -
          defectGlobal (B + 2) (t + 1) (evol w 1) - dD1 =
          sumNat 7 (fun j => d101 (evol g 1) ((j : Int) - 3) * (-2 : Int) ^ (t + B1 + 5 - j)) - dD1 := by omega
      rw [hclean]; exact hmD1

/-- For every `k ≥ 1`, every finite row `u` supported in `[-L, t]`, and every target triple
    `(a, b, c) : Int × Int × Int`, there exist `L' ≥ L` and a finite row `v` supported in
    `[-L', t]` agreeing with `u` everywhere on `[-L, ∞)` whose `(finiteX · 0, finiteB · 0, finiteB · 1)`
    realizes `(a, b, c)` modulo `3^k`. -/
theorem bulk_splice_surjective_mod_three_pow (k L t : Nat) (hk : 1 ≤ k) (u : Int → Bool)
    (hL : ∀ x : Int, x < -(L : Int) → u x = false)
    (hR : ∀ x : Int, (t : Int) < x → u x = false)
    (a b c : Int) :
    ∃ (L' : Nat) (v : Int → Bool), L ≤ L' ∧
      (∀ x : Int, x < -(L' : Int) → v x = false) ∧
      (∀ x : Int, (t : Int) < x → v x = false) ∧
      (∀ x : Int, -(L : Int) ≤ x → v x = u x) ∧
      let M : Int := ((3 ^ k : Nat) : Int)
      (finiteX v (-(L' : Int)) (L' + t) 0 - a) % M = 0 ∧
      (finiteB v (-(L' : Int)) (L' + t) 0 - b) % M = 0 ∧
      (finiteB v (-(L' : Int)) (L' + t) 1 - c) % M = 0 := by
  let M : Int := ((3 ^ k : Nat) : Int)
  let inv : Int := invNegTwoModThreePow k
  have hMpos : 0 < M := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hinv : ((-2) * inv - 1) % M = 0 := negTwo_mul_invNegTwoModThreePow k
  have hpowM1 : ∀ m : Nat, 1 ≤ m → 3 ^ (k - 1) ∣ m → ((-2 : Int) ^ (m - 1) - inv) % M = 0 := by
    intro m hm hdvd
    have hpm := negTwo_mod_of_dvd k m hk hdvd
    have hrel : (-2) * (-2 : Int) ^ (m - 1) = (-2 : Int) ^ m := by
      have : m = (m - 1) + 1 := by omega
      conv => rhs; rw [this, negTwo_succ]
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hinv
    obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hpm
    have hdiff : (-2 : Int) ^ (m - 1) - inv = M * (inv * q2 - (-2 : Int) ^ (m - 1) * q1) := by
      have e1 : (-2) * inv = 1 + M * q1 := by dsimp only [M, inv] at hq1 ⊢; omega
      have e2 : (-2) * (-2 : Int) ^ (m - 1) = 1 + M * q2 := by dsimp only [M] at hq2 ⊢; rw [hrel]; omega
      grind
    rw [hdiff, Int.mul_emod_right]
  have hstep1 : ∀ m : Nat, 6 ≤ m → 3 ^ (k - 1) ∣ m →
      (Signed.bit (gadget1 (-1)) * (-2 : Int) ^ (m + 1) + Signed.bit (gadget1 0) * (-2 : Int) ^ m +
        Signed.bit (gadget1 1) * (-2 : Int) ^ (m - 1) - 1) % M = 0 ∧
      (sumNat 5 (fun j => d101 gadget1 ((j : Int) - 2) * (-2 : Int) ^ (m + 3 - j)) - 0) % M = 0 ∧
      (sumNat 7 (fun j => d101 (evol gadget1 1) ((j : Int) - 3) * (-2 : Int) ^ (m + 5 - j)) - 0) % M = 0 := by
    intro m hm hdvd
    have hpm := negTwo_mod_of_dvd k m hk hdvd
    have h0 : sumNat 5 (fun j => d101 gadget1 ((j : Int) - 2) * (-2 : Int) ^ (m + 3 - j)) = 0 := by
      simp [sumNat, d101, is101At, Signed.hole, gadget1, Signed.bit]
    have h1 : sumNat 7 (fun j => d101 (evol gadget1 1) ((j : Int) - 3) * (-2 : Int) ^ (m + 5 - j)) = 0 := by
      simp [sumNat, d101, is101At, Signed.hole, evol_one_eq, rule, gadget1, Signed.bit]
    rw [h0, h1]
    refine ⟨?_, by simp, by simp⟩
    have hv : Signed.bit (gadget1 (-1)) * (-2 : Int) ^ (m + 1) + Signed.bit (gadget1 0) * (-2 : Int) ^ m +
        Signed.bit (gadget1 1) * (-2 : Int) ^ (m - 1) = (-2 : Int) ^ m := by
      simp [gadget1, Signed.bit]
    rw [hv]; exact hpm
  have hstep11 : ∀ m : Nat, 6 ≤ m → 3 ^ (k - 1) ∣ m →
      (Signed.bit (gadget11 (-1)) * (-2 : Int) ^ (m + 1) + Signed.bit (gadget11 0) * (-2 : Int) ^ m +
        Signed.bit (gadget11 1) * (-2 : Int) ^ (m - 1) - (-inv)) % M = 0 ∧
      (sumNat 5 (fun j => d101 gadget11 ((j : Int) - 2) * (-2 : Int) ^ (m + 3 - j)) - 0) % M = 0 ∧
      (sumNat 7 (fun j => d101 (evol gadget11 1) ((j : Int) - 3) * (-2 : Int) ^ (m + 5 - j)) - (-2)) % M = 0 := by
    intro m hm hdvd
    have hpm := negTwo_mod_of_dvd k m hk hdvd
    have hpm1 := hpowM1 m (by omega) hdvd
    have h0 : sumNat 5 (fun j => d101 gadget11 ((j : Int) - 2) * (-2 : Int) ^ (m + 3 - j)) = 0 := by
      simp [sumNat, d101, is101At, Signed.hole, gadget11, Signed.bit]
    have h1 : sumNat 7 (fun j => d101 (evol gadget11 1) ((j : Int) - 3) * (-2 : Int) ^ (m + 5 - j)) = (-2 : Int) ^ (m + 1) := by
      simp [sumNat, d101, is101At, Signed.hole, evol_one_eq, rule, gadget11, Signed.bit]
    rw [h0, h1]
    refine ⟨?_, by simp, ?_⟩
    · have hv : Signed.bit (gadget11 (-1)) * (-2 : Int) ^ (m + 1) + Signed.bit (gadget11 0) * (-2 : Int) ^ m +
          Signed.bit (gadget11 1) * (-2 : Int) ^ (m - 1) = (-2 : Int) ^ m + (-2 : Int) ^ (m - 1) := by
        simp [gadget11, Signed.bit]
      rw [hv]
      have hrel : (-2 : Int) ^ m = (-2) * (-2 : Int) ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv => lhs; rw [this, negTwo_succ]
      rw [hrel]
      have hdiff : (-2) * (-2 : Int) ^ (m - 1) + (-2 : Int) ^ (m - 1) - (-inv) =
          ((-2 : Int) ^ (m - 1) - inv) * (-1) := by omega
      rw [hdiff]; exact mod_mul_eq_zero hpm1
    · rw [negTwo_succ]
      have hdiff : (-2) * (-2 : Int) ^ m - (-2) = ((-2 : Int) ^ m - 1) * (-2) := by grind
      rw [hdiff]; exact mod_mul_eq_zero hpm
  have hstep101 : ∀ m : Nat, 6 ≤ m → 3 ^ (k - 1) ∣ m →
      (Signed.bit (gadget101 (-1)) * (-2 : Int) ^ (m + 1) + Signed.bit (gadget101 0) * (-2 : Int) ^ m +
        Signed.bit (gadget101 1) * (-2 : Int) ^ (m - 1) - (5 * inv)) % M = 0 ∧
      (sumNat 5 (fun j => d101 gadget101 ((j : Int) - 2) * (-2 : Int) ^ (m + 3 - j)) - (-2)) % M = 0 ∧
      (sumNat 7 (fun j => d101 (evol gadget101 1) ((j : Int) - 3) * (-2 : Int) ^ (m + 5 - j)) - 4) % M = 0 := by
    intro m hm hdvd
    have hpm := negTwo_mod_of_dvd k m hk hdvd
    have hpm1 := hpowM1 m (by omega) hdvd
    have h0 : sumNat 5 (fun j => d101 gadget101 ((j : Int) - 2) * (-2 : Int) ^ (m + 3 - j)) = (-2 : Int) ^ (m + 1) := by
      simp [sumNat, d101, is101At, Signed.hole, gadget101, Signed.bit]
    have h1 : sumNat 7 (fun j => d101 (evol gadget101 1) ((j : Int) - 3) * (-2 : Int) ^ (m + 5 - j)) = (-2 : Int) ^ (m + 2) := by
      simp [sumNat, d101, is101At, Signed.hole, evol_one_eq, rule, gadget101, Signed.bit]
    rw [h0, h1]
    refine ⟨?_, ?_, ?_⟩
    · have hv : Signed.bit (gadget101 (-1)) * (-2 : Int) ^ (m + 1) + Signed.bit (gadget101 0) * (-2 : Int) ^ m +
          Signed.bit (gadget101 1) * (-2 : Int) ^ (m - 1) = (-2 : Int) ^ (m + 1) + (-2 : Int) ^ (m - 1) := by
        simp [gadget101, Signed.bit]
      rw [hv]
      have hrel : (-2 : Int) ^ (m + 1) = 4 * (-2 : Int) ^ (m - 1) := by
        have : m + 1 = (m - 1) + 1 + 1 := by omega
        conv => lhs; rw [this, negTwo_succ, negTwo_succ]
        grind
      rw [hrel]
      have hdiff : 4 * (-2 : Int) ^ (m - 1) + (-2 : Int) ^ (m - 1) - 5 * inv = ((-2 : Int) ^ (m - 1) - inv) * 5 := by grind
      rw [hdiff]; exact mod_mul_eq_zero hpm1
    · rw [negTwo_succ]
      have hdiff : (-2) * (-2 : Int) ^ m - (-2) = ((-2 : Int) ^ m - 1) * (-2) := by grind
      rw [hdiff]; exact mod_mul_eq_zero hpm
    · rw [negTwo_succ (m + 1), negTwo_succ m]
      have hdiff : (-2) * ((-2) * (-2 : Int) ^ m) - 4 = ((-2 : Int) ^ m - 1) * 4 := by grind
      rw [hdiff]; exact mod_mul_eq_zero hpm
  let N0 := negaGlobal L t u
  let D0 := defectGlobal (L + 1) t u
  let D1 := defectGlobal (L + 2) (t + 1) (evol u 1)
  let c3 : Nat := ((inv * (b - D0)) % M).toNat
  have hc3 : (c3 : Int) = (inv * (b - D0)) % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  let c2 : Nat := ((inv * (c - D1 - 4 * (c3 : Int))) % M).toNat
  have hc2 : (c2 : Int) = (inv * (c - D1 - 4 * (c3 : Int))) % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  let c1 : Nat := ((a - N0 - (c3 : Int) * (5 * inv) - (c2 : Int) * (-inv)) % M).toNat
  have hc1 : (c1 : Int) = (a - N0 - (c3 : Int) * (5 * inv) - (c2 : Int) * (-inv)) % M :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hg1 : ∀ d : Int, (d < -1 ∨ 1 < d) → gadget1 d = false := by
    intro d hd; unfold gadget1; simp [show d ≠ 0 by omega]
  have hg11 : ∀ d : Int, (d < -1 ∨ 1 < d) → gadget11 d = false := by
    intro d hd; unfold gadget11; simp [show d ≠ 0 by omega, show d ≠ 1 by omega]
  have hg101 : ∀ d : Int, (d < -1 ∨ 1 < d) → gadget101 d = false := by
    intro d hd; unfold gadget101; simp [show d ≠ -1 by omega, show d ≠ 1 by omega]
  obtain ⟨L1, v1, hL01, hv1L, hv1R, hv1Eq, hN1, hD01, hD11⟩ :=
    splice_many_gadgets k gadget101 hg101 (5 * inv) (-2) 4 hstep101 c3 L t u hL hR
  obtain ⟨L2, v2, hL12, hv2L, hv2R, hv2Eq, hN2, hD02, hD12⟩ :=
    splice_many_gadgets k gadget11 hg11 (-inv) 0 (-2) hstep11 c2 L1 t v1 hv1L hv1R
  obtain ⟨L3, v3, hL23, hv3L, hv3R, hv3Eq, hN3, hD03, hD13⟩ :=
    splice_many_gadgets k gadget1 hg1 1 0 0 hstep1 c1 L2 t v2 hv2L hv2R
  have hsolve : ∀ d : Int, ((-2) * ((inv * d) % M) - d) % M = 0 := by
    intro d
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hinv
    have hmod := (Int.mul_ediv_add_emod (inv * d) M).symm
    have hdiff : (-2) * ((inv * d) % M) - d = M * (q1 * d + 2 * ((inv * d) / M)) := by
      have e1 : (-2) * inv = 1 + M * q1 := by omega
      grind
    rw [hdiff, Int.mul_emod_right]
  refine ⟨L3, v3, by omega, hv3L, hv3R, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hv3Eq x (by omega), hv2Eq x (by omega), hv1Eq x hx]
  · rw [← negaGlobal_eq_finiteX]
    have htot : (negaGlobal L3 t v3 - (N0 + (c3 : Int) * (5 * inv) + (c2 : Int) * (-inv) + (c1 : Int))) % M = 0 := by
      have hs : negaGlobal L3 t v3 - (N0 + (c3 : Int) * (5 * inv) + (c2 : Int) * (-inv) + (c1 : Int)) =
          (negaGlobal L3 t v3 - (negaGlobal L2 t v2 + (c1 : Int) * 1)) +
          ((negaGlobal L2 t v2 - (negaGlobal L1 t v1 + (c2 : Int) * (-inv))) +
          (negaGlobal L1 t v1 - (N0 + (c3 : Int) * (5 * inv)))) := by omega
      rw [hs]; exact mod_add_eq_zero hN3 (mod_add_eq_zero hN2 hN1)
    have hhit : (N0 + (c3 : Int) * (5 * inv) + (c2 : Int) * (-inv) + (c1 : Int) - a) % M = 0 := by
      rw [hc1]
      have hmod := (Int.mul_ediv_add_emod (a - N0 - (c3 : Int) * (5 * inv) - (c2 : Int) * (-inv)) M).symm
      have hdiff : N0 + (c3 : Int) * (5 * inv) + (c2 : Int) * (-inv) +
          (a - N0 - (c3 : Int) * (5 * inv) - (c2 : Int) * (-inv)) % M - a =
          M * (-((a - N0 - (c3 : Int) * (5 * inv) - (c2 : Int) * (-inv)) / M)) := by
        rw [Int.mul_neg]; grind
      rw [hdiff, Int.mul_emod_right]
    have hcomb : negaGlobal L3 t v3 - a =
        (negaGlobal L3 t v3 - (N0 + (c3 : Int) * (5 * inv) + (c2 : Int) * (-inv) + (c1 : Int))) +
        (N0 + (c3 : Int) * (5 * inv) + (c2 : Int) * (-inv) + (c1 : Int) - a) := by omega
    rw [hcomb]; exact mod_add_eq_zero htot hhit
  · rw [← defectGlobal_eq_finiteB L3 t v3 hv3L hv3R]
    have htot : (defectGlobal (L3 + 1) t v3 - (D0 + (c3 : Int) * (-2))) % M = 0 := by
      have hs : defectGlobal (L3 + 1) t v3 - (D0 + (c3 : Int) * (-2)) =
          (defectGlobal (L3 + 1) t v3 - (defectGlobal (L2 + 1) t v2 + (c1 : Int) * 0)) +
          ((defectGlobal (L2 + 1) t v2 - (defectGlobal (L1 + 1) t v1 + (c2 : Int) * 0)) +
          (defectGlobal (L1 + 1) t v1 - (D0 + (c3 : Int) * (-2)))) := by omega
      rw [hs]; exact mod_add_eq_zero hD03 (mod_add_eq_zero hD02 hD01)
    have hhit : (D0 + (c3 : Int) * (-2) - b) % M = 0 := by
      rw [hc3]
      have h1 := hsolve (b - D0)
      have h2 : D0 + ((inv * (b - D0)) % M) * (-2) - b = (-2) * ((inv * (b - D0)) % M) - (b - D0) := by omega
      rw [h2]; exact h1
    have hcomb : defectGlobal (L3 + 1) t v3 - b =
        (defectGlobal (L3 + 1) t v3 - (D0 + (c3 : Int) * (-2))) + (D0 + (c3 : Int) * (-2) - b) := by omega
    rw [hcomb]; exact mod_add_eq_zero htot hhit
  · rw [← defectGlobal_eq_finiteB_step1 L3 t v3 hv3L hv3R]
    have htot : (defectGlobal (L3 + 2) (t + 1) (evol v3 1) - (D1 + (c3 : Int) * 4 + (c2 : Int) * (-2))) % M = 0 := by
      have hs : defectGlobal (L3 + 2) (t + 1) (evol v3 1) - (D1 + (c3 : Int) * 4 + (c2 : Int) * (-2)) =
          (defectGlobal (L3 + 2) (t + 1) (evol v3 1) - (defectGlobal (L2 + 2) (t + 1) (evol v2 1) + (c1 : Int) * 0)) +
          ((defectGlobal (L2 + 2) (t + 1) (evol v2 1) - (defectGlobal (L1 + 2) (t + 1) (evol v1 1) + (c2 : Int) * (-2))) +
          (defectGlobal (L1 + 2) (t + 1) (evol v1 1) - (D1 + (c3 : Int) * 4))) := by omega
      rw [hs]; exact mod_add_eq_zero hD13 (mod_add_eq_zero hD12 hD11)
    have hhit : (D1 + (c3 : Int) * 4 + (c2 : Int) * (-2) - c) % M = 0 := by
      rw [hc2]
      have h1 := hsolve (c - D1 - 4 * (c3 : Int))
      have h2 : D1 + (c3 : Int) * 4 + ((inv * (c - D1 - 4 * (c3 : Int))) % M) * (-2) - c =
          (-2) * ((inv * (c - D1 - 4 * (c3 : Int))) % M) - (c - D1 - 4 * (c3 : Int)) := by omega
      rw [h2]; exact h1
    have hcomb : defectGlobal (L3 + 2) (t + 1) (evol v3 1) - c =
        (defectGlobal (L3 + 2) (t + 1) (evol v3 1) - (D1 + (c3 : Int) * 4 + (c2 : Int) * (-2))) +
        (D1 + (c3 : Int) * 4 + (c2 : Int) * (-2) - c) := by omega
    rw [hcomb]; exact mod_add_eq_zero htot hhit

end Ruliology.CellularAutomata.Rule30NegabinaryCenterSplit
