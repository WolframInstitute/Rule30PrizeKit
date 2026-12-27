module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30PeriodFourLockTower
public import Ruliology.CellularAutomata.Rule30SingletonTowerAvoidance
public import Ruliology.CellularAutomata.Rule30PeriodFourNearWallFlushing
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodFourTenBitHealing

/-!
# Ten-bit outer-suffix healing and two-boundary period-four ether sandwich locking

Combines `Rule30PeriodFourNearWallFlushing` (`670`-column all-tail near-wall flushing for `K₁ ≤ 8`)
with the six `7168`-lane certificates in `Rule30Certificates.PeriodFourTenBitHealing`:

1. Ten-bit (`K ≤ 10`, `mask < 2 ^ K`) outer-suffix self-healing for all `L ≥ 67`:
   - `etherPerturbed_ten_bit_heals_ge_67`, `etherPerturbed_ten_bit_heals_ge_70`,
     `etherPerturbed_ten_bit_white_col1_locked`, `singleton_eastRow_ne_etherPerturbed_ten_bit`:
     across all six alignments `(w, j0, s) ∈ canonicalAlignmentsP4`, `etherPerturbed j0 s L K mask`
     (`L ≥ 67`, `K ≤ 10`, `mask < 2 ^ K`, followed by zeros) enters `InEtherWallAt j0 s` in the
     original alignment at tick `475` (whereas at `L = 66`, `mask = 509` on `(w0011, 4, 0)` does
     not enter at tick `475`).

2. Two-boundary period-four ether sandwiches (`etherSandwich`):
   - `etherSandwich`, `etherSandwich_col0`, `etherSandwich_finSupp`,
     `etherSandwich_zero_nearWall_eq_etherPerturbed`, `etherSandwich_zero_both_eq_etherPrefix`,
     `etherSandwich_mono_K₂`, `etherSandwich_pure_nearWall_eq_etherPerturbed`: configurations on
     `p ≥ 1` with a `K₁`-bit near-wall prefix `mask₁` on `1 .. K₁`, an interior `(j0, s)` ether
     slab of length `L_slab` on `K₁ + 1 .. K₁ + L_slab`, a `K₂`-bit outer suffix `mask₂` on
     `K₁ + L_slab + 1 .. K₁ + L_slab + K₂`, and zeros beyond.
   - `etherSandwich_non_ether_nearWall_locks_all_outer`: when `K₁ ≤ 8`, `670 ≤ K₁ + L_slab`, and
     `1 .. K₁` differs from `(j0, s)` ether, `etherSandwich` enters an aligned `InEtherWallAt`
     rung `d' ≤ 1` by tick `664` for every `K₂ : Nat` and every `mask₂ : Nat`.
   - `etherSandwich_pure_nearWall_locks_ten_bit`, `etherSandwich_self_locks`,
     `etherSandwich_white_col1_locked`, `etherSandwich_non_ether_nearWall_white_col1_locked`:
     across all `262,144` boundary pairs (`K₁ ≤ 8`, `K₂ ≤ 10`, `mask₂ < 2 ^ K₂`) and all slab
     lengths `L_slab ≥ 670`, `etherSandwich` enters an aligned `InEtherWallAt` rung by tick `664`
     and locks white-time column `1` to period `4`.
   - `singleton_eastRow_ne_etherSandwich`, `singleton_eastRow_ne_etherSandwich_unbounded_outer`,
     `singleton_drv_mul4_eastRow_ne_etherSandwich`,
     `singleton_least_period_four_eastRow_ne_etherSandwich`: excludes `eastRow T` and driven
     period-multiples `drv (wordAt w) (eastRow T) (4 * m)` from matching `etherSandwich` under
     matched periodic center tails.

These theorems assume zero continuation beyond `K₁ + L_slab + K₂` in the pure near-wall branch and
hypotheses on a periodic center tail for the singleton corollaries; least period four and Prize
Problem 1 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFourTwoBoundarySandwich

open Rule30Jen (rule)
open Rule30Prize (center)
open Rule30ZeroBoundary (FinSupp)
open Rule30Ether (ether drv drv_col0 drv_init wordAt aligned w0001 w0011 w0111)
open Rule30PeriodFourLockTower (widthAt winDrv InEtherWallAt col1_white_locked_at)
open Rule30SingletonTowerAvoidance (eastRow singleton_never_locks_white_col1_period_four
  singleton_least_period_four_never_enters_tower_all_d)
open Rule30PeriodFourNearWallFlushing (canonicalAlignmentsP4 etherPrefix etherPerturbed
  etherPerturbed_zero_width_eq_etherPrefix etherPerturbed_mono_K checkAlign10BitAllP4_sound
  drv_mul4_add nearWall_defect_flushes_slab670_all_tails)
open Rule30PeriodFourTwoBoundarySandwich.Certs (ten_bit_pass_6_0 ten_bit_pass_5_0
  ten_bit_pass_0_0 ten_bit_pass_1_3 ten_bit_pass_4_0 ten_bit_pass_2_2)

private theorem aligned_mem_canonicalAlignmentsP4_sw {w : List Bool} {j0 s : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4) :
    aligned w j0 s = true := by
  unfold canonicalAlignmentsP4 at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide


/-! ### Section 1: Two-Boundary Ether Sandwich Definitions and Reduction Identities -/

/-- Two-boundary Period-4 ether sandwich configuration on `p ≥ 1`:
`K₁`-bit near-wall prefix `mask₁` on `1 .. K₁`, pure `(j0, s)` ether slab of width `L_slab` on
`K₁ + 1 .. K₁ + L_slab`, `K₂`-bit outer-edge defect `mask₂` on
`K₁ + L_slab + 1 .. K₁ + L_slab + K₂`, and `false` at `p = 0` and beyond `K₁ + L_slab + K₂`. -/
def etherSandwich (j0 s K₁ L_slab K₂ mask₁ mask₂ p : Nat) : Bool :=
  if decide (1 ≤ p) && decide (p ≤ K₁) then mask₁.testBit (p - 1)
  else if decide (K₁ < p) && decide (p ≤ K₁ + L_slab) then ether (j0 + p) s
  else if decide (K₁ + L_slab < p) && decide (p ≤ K₁ + L_slab + K₂) then
    mask₂.testBit (p - K₁ - L_slab - 1)
  else false

/-- `etherSandwich` evaluates to `false` at column `0`. -/
theorem etherSandwich_col0 (j0 s K₁ L_slab K₂ mask₁ mask₂ : Nat) :
    etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂ 0 = false := rfl

/-- `etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂` has finite support bounded by
`K₁ + L_slab + K₂`. -/
theorem etherSandwich_finSupp (j0 s K₁ L_slab K₂ mask₁ mask₂ : Nat) :
    FinSupp (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) ∧
      ∀ p : Nat, K₁ + L_slab + K₂ < p →
        etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂ p = false := by
  have hb : ∀ p : Nat, K₁ + L_slab + K₂ < p →
      etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂ p = false := by
    intro p hp
    unfold etherSandwich
    simp [show ¬ (p ≤ K₁) by omega, show ¬ (p ≤ K₁ + L_slab) by omega,
          show ¬ (p ≤ K₁ + L_slab + K₂) by omega]
  exact ⟨⟨K₁ + L_slab + K₂, hb⟩, hb⟩

/-- Zero near-wall width `K₁ = 0` reduces `etherSandwich` directly to `etherPerturbed`. -/
theorem etherSandwich_zero_nearWall_eq_etherPerturbed (j0 s L_slab K₂ mask₁ mask₂ : Nat) :
    etherSandwich j0 s 0 L_slab K₂ mask₁ mask₂ = etherPerturbed j0 s L_slab K₂ mask₂ := by
  funext p
  unfold etherSandwich etherPerturbed
  have h0 : (decide (1 ≤ p) && decide (p ≤ 0)) = false := by
    cases p <;> rfl
  rw [h0]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
  have h1 : (decide (0 < p) && decide (p ≤ L_slab)) = (decide (1 ≤ p) && decide (p ≤ L_slab)) := by
    cases p <;> rfl
  rw [h1]

/-- Zero near-wall and outer defect widths (`K₁ = 0, K₂ = 0`) reduce `etherSandwich` to
`etherPrefix`. -/
theorem etherSandwich_zero_both_eq_etherPrefix (j0 s L_slab mask₁ mask₂ : Nat) :
    etherSandwich j0 s 0 L_slab 0 mask₁ mask₂ = etherPrefix j0 s L_slab := by
  rw [etherSandwich_zero_nearWall_eq_etherPerturbed,
      etherPerturbed_zero_width_eq_etherPrefix]

/-- Padding outer defect width from `K₂` to `K₂' ≥ K₂` leaves `etherSandwich` unchanged whenever
`mask₂ < 2 ^ K₂`. -/
theorem etherSandwich_mono_K₂ {j0 s K₁ L_slab K₂ K₂' mask₁ mask₂ : Nat}
    (hle : K₂ ≤ K₂') (hmask₂ : mask₂ < 2 ^ K₂) :
    etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂ =
      etherSandwich j0 s K₁ L_slab K₂' mask₁ mask₂ := by
  funext p
  unfold etherSandwich
  by_cases h1 : decide (1 ≤ p) && decide (p ≤ K₁)
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : decide (K₁ < p) && decide (p ≤ K₁ + L_slab)
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : K₁ + L_slab < p
      · by_cases hp1 : p ≤ K₁ + L_slab + K₂
        · simp [hgt, hp1, show p ≤ K₁ + L_slab + K₂' by omega]
        · by_cases hp2 : p ≤ K₁ + L_slab + K₂'
          · have hbit : mask₂.testBit (p - K₁ - L_slab - 1) = false := by
              refine Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmask₂ ?_)
              exact Nat.pow_le_pow_right (by decide) (by omega)
            simp [hgt, hp1, hp2, hbit]
          · simp [hgt, hp1, hp2]
      · simp [hgt]

/-- Whenever `mask₁` matches `ether (j0 + p) s` across all near-wall sites `1 ≤ p ≤ K₁`,
`etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂` equals
`etherPerturbed j0 s (K₁ + L_slab) K₂ mask₂` pointwise across all `p ∈ ℕ`. -/
theorem etherSandwich_pure_nearWall_eq_etherPerturbed
    {j0 s K₁ L_slab K₂ mask₁ mask₂ : Nat}
    (hpure : ∀ p : Nat, 1 ≤ p → p ≤ K₁ → mask₁.testBit (p - 1) = ether (j0 + p) s) :
    etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂ =
      etherPerturbed j0 s (K₁ + L_slab) K₂ mask₂ := by
  funext p
  unfold etherSandwich etherPerturbed
  by_cases hp1 : 1 ≤ p
  · by_cases hK1 : p ≤ K₁
    · simp [hp1, hK1, show p ≤ K₁ + L_slab by omega, hpure p hp1 hK1]
    · by_cases hslab : p ≤ K₁ + L_slab
      · simp [hp1, hK1, hslab, show K₁ < p by omega]
      · simp only [hp1, hK1, hslab, show K₁ < p by omega, show K₁ + L_slab < p by omega,
                   decide_true, decide_false, Bool.true_and, Bool.and_false,
                   Bool.false_eq_true, ↓reduceIte]
        have hsub : p - K₁ - L_slab - 1 = p - (K₁ + L_slab) - 1 := by omega
        by_cases hK2 : p ≤ K₁ + L_slab + K₂
        · simp [hK2, hsub]
        · simp [hK2]
  · simp [hp1, show ¬ (K₁ < p) by omega, show ¬ (K₁ + L_slab < p) by omega]



/-- Across all six canonical Period-4 alignments `(w, j0, s) ∈ canonicalAlignmentsP4`, every
integer pure-ether prefix width `L ≥ 67`, every perturbation width `K ≤ 10`, and every
`mask < 2 ^ K`, `etherPerturbed j0 s L K mask` self-heals into
`InEtherWallAt j0 s ((L - 67) / 7 + delta)` (`delta ≤ 12`) at tick `475`. -/
theorem etherPerturbed_ten_bit_heals_ge_67 {w : List Bool} {j0 s L K mask : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4) (hL : 67 ≤ L) (hK : K ≤ 10) (hm : mask < 2 ^ K) :
    ∃ delta : Nat, delta ≤ 12 ∧
      InEtherWallAt j0 s ((L - 67) / 7 + delta) (475 % 4)
        (winDrv w (widthAt j0 ((L - 67) / 7 + delta)) (etherPerturbed j0 s L K mask) 475) := by
  rw [etherPerturbed_mono_K hK hm]
  have hm10 : mask < 1024 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hK)
  let d := (L - 67) / 7
  let r := (L - 67) % 7
  have hr : r < 7 := Nat.mod_lt _ (by decide)
  have hL_eq : L = 7 * d + (67 + r) := by dsimp [d, r]; omega
  have hres : ∃ delta : Nat, delta ≤ 12 ∧
      InEtherWallAt j0 s (d + delta) (475 % 4)
        (winDrv w (widthAt j0 (d + delta))
          (etherPerturbed j0 s (7 * d + (67 + r)) 10 mask) 475) := by
    unfold canonicalAlignmentsP4 at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ((checkAlign10BitAllP4_sound (w := w0001) (by decide) ten_bit_pass_6_0) d r hr hm10).2
    · exact ((checkAlign10BitAllP4_sound (w := w0001) (by decide) ten_bit_pass_5_0) d r hr hm10).2
    · exact ((checkAlign10BitAllP4_sound (w := w0011) (by decide) ten_bit_pass_0_0) d r hr hm10).2
    · exact ((checkAlign10BitAllP4_sound (w := w0011) (by decide) ten_bit_pass_1_3) d r hr hm10).2
    · exact ((checkAlign10BitAllP4_sound (w := w0011) (by decide) ten_bit_pass_4_0) d r hr hm10).2
    · exact ((checkAlign10BitAllP4_sound (w := w0111) (by decide) ten_bit_pass_2_2) d r hr hm10).2
  rwa [← hL_eq] at hres

/-- Brick-multiple corollary at `L ≥ 70` (`10` spatial period-7 bricks) for `K ≤ 10`,
`mask < 2 ^ K`. -/
theorem etherPerturbed_ten_bit_heals_ge_70 {w : List Bool} {j0 s L K mask : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4) (hL : 70 ≤ L) (hK : K ≤ 10) (hm : mask < 2 ^ K) :
    ∃ delta : Nat, delta ≤ 13 ∧
      InEtherWallAt j0 s ((L - 70) / 7 + delta) (475 % 4)
        (winDrv w (widthAt j0 ((L - 70) / 7 + delta)) (etherPerturbed j0 s L K mask) 475) := by
  obtain ⟨delta, hd, hw⟩ := etherPerturbed_ten_bit_heals_ge_67 hmem (by omega : 67 ≤ L) hK hm
  let diff := (L - 67) / 7 - (L - 70) / 7
  have hdiff : diff ≤ 1 := by dsimp [diff]; omega
  have heq : (L - 67) / 7 + delta = (L - 70) / 7 + (diff + delta) := by dsimp [diff]; omega
  rw [heq] at hw
  exact ⟨diff + delta, by omega, hw⟩

/-- Every 10-bit outer-perturbed ether prefix `etherPerturbed j0 s L K mask` (`L ≥ 67`, `K ≤ 10`,
`mask < 2 ^ K`) across all six canonical Period-4 alignments locks white-time column `1` to period
`4` from tick `475` onward. -/
theorem etherPerturbed_ten_bit_white_col1_locked {w : List Bool} {j0 s L K mask : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4) (hL : 67 ≤ L) (hK : K ≤ 10) (hm : mask < 2 ^ K) :
    ∀ t : Nat, 475 ≤ t → wordAt w t = false →
      drv (wordAt w) (etherPerturbed j0 s L K mask) (t + 4) 1 =
        drv (wordAt w) (etherPerturbed j0 s L K mask) t 1 := by
  obtain ⟨delta, _, hentry⟩ := etherPerturbed_ten_bit_heals_ge_67 hmem hL hK hm
  have hal := aligned_mem_canonicalAlignmentsP4_sw hmem
  intro t ht hwt
  have hlock := (col1_white_locked_at hal ((L - 67) / 7 + delta) 475
    (etherPerturbed j0 s L K mask) hentry).2 1 (by decide) t ht hwt
  simpa using hlock

/-- Under `∀ u, center (T + u) = wordAt w u`, the singleton slice `eastRow T` never equals any
10-bit outer-perturbed ether prefix `etherPerturbed j0 s L K mask`
(`(w, j0, s) ∈ canonicalAlignmentsP4`, `L ≥ 67`, `K ≤ 10`, `mask < 2 ^ K`). -/
theorem singleton_eastRow_ne_etherPerturbed_ten_bit {T : Nat} {w : List Bool}
    {j0 s L K mask : Nat} (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hc : ∀ u : Nat, center (T + u) = wordAt w u)
    (hL : 67 ≤ L) (hK : K ≤ 10) (hm : mask < 2 ^ K) :
    eastRow T ≠ etherPerturbed j0 s L K mask := by
  intro heq
  refine singleton_never_locks_white_col1_period_four hc ⟨475, 1, by decide, fun t ht hwt => ?_⟩
  rw [heq, Nat.mul_one]
  exact etherPerturbed_ten_bit_white_col1_locked hmem hL hK hm t ht hwt


/-! ### Section 4: Two-Boundary Ether Sandwich Self-Locking and Singleton Slice Exclusion -/

/-- Case 1 (Non-ether near-wall prefix, unbounded outer defect width `∀ K₂ ∈ ℕ, ∀ mask₂ ∈ ℕ`):
whenever `K₁ ≤ 8`, `670 ≤ K₁ + L_slab` (in particular whenever `670 ≤ L_slab`), and `mask₁` differs
from `ether (j0 + p) s` at some site `1 ≤ p ≤ K₁`, `etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂`
enters an aligned `InEtherWallAt` rung `d' ≤ 1` by tick `t ≤ 664` for every `K₂ ∈ ℕ` and every
`mask₂ ∈ ℕ`. -/
theorem etherSandwich_non_ether_nearWall_locks_all_outer
    {w : List Bool} {j0 s K₁ L_slab : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hK₁ : K₁ ≤ 8) (hL : 670 ≤ K₁ + L_slab)
    (K₂ mask₁ mask₂ : Nat)
    (hdiff : ∃ p : Nat, 1 ≤ p ∧ p ≤ K₁ ∧ mask₁.testBit (p - 1) ≠ ether (j0 + p) s) :
    ∃ j0' s' d' t : Nat,
      aligned w j0' s' = true ∧ d' ≤ 1 ∧ t ≤ 664 ∧
      InEtherWallAt j0' s' d' (t % 4)
        (winDrv w (widthAt j0' d') (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) t) := by
  let R := etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂
  have hbuf : ∀ p : Nat, K₁ + 1 ≤ p → p ≤ 670 → R p = ether (j0 + p) s := by
    intro p hlo hhi
    dsimp [R]; unfold etherSandwich
    simp [show ¬ (p ≤ K₁) by omega, show K₁ < p by omega, show p ≤ K₁ + L_slab by omega]
  rcases nearWall_defect_flushes_slab670_all_tails hmem hK₁ R hbuf with hall | hflush
  · obtain ⟨p₀, hp1, hpK, hne⟩ := hdiff
    have hRp₀ : R p₀ = mask₁.testBit (p₀ - 1) := by
      dsimp [R]; unfold etherSandwich; simp [hp1, hpK]
    exact False.elim (hne (hRp₀ ▸ hall p₀ hp1 hpK))
  · exact hflush

/-- Case 2 (Pure-ether near-wall prefix, arbitrary `K₁ ∈ ℕ` and `K₂ ≤ 10`):
whenever `mask₁` agrees with `ether (j0 + p) s` on `1 .. K₁`, `67 ≤ K₁ + L_slab`, `K₂ ≤ 10`, and
`mask₂ < 2 ^ K₂`, `etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂` self-heals into
`InEtherWallAt j0 s (((K₁ + L_slab) - 67) / 7 + delta)` (`delta ≤ 12`) at tick `475`. -/
theorem etherSandwich_pure_nearWall_locks_ten_bit
    {w : List Bool} {j0 s K₁ L_slab K₂ mask₁ mask₂ : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hpure : ∀ p : Nat, 1 ≤ p → p ≤ K₁ → mask₁.testBit (p - 1) = ether (j0 + p) s)
    (hL : 67 ≤ K₁ + L_slab) (hK₂ : K₂ ≤ 10) (hm₂ : mask₂ < 2 ^ K₂) :
    ∃ delta : Nat, delta ≤ 12 ∧
      InEtherWallAt j0 s (((K₁ + L_slab) - 67) / 7 + delta) (475 % 4)
        (winDrv w (widthAt j0 (((K₁ + L_slab) - 67) / 7 + delta))
          (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) 475) := by
  rw [etherSandwich_pure_nearWall_eq_etherPerturbed hpure]
  exact etherPerturbed_ten_bit_heals_ge_67 hmem hL hK₂ hm₂

/-- Two-boundary Period-4 ether sandwich self-locking theorem across all six canonical alignments
`(w, j0, s) ∈ canonicalAlignmentsP4`: for every `K₁ ≤ 8`, every interior slab width `L_slab ≥ 670`,
every `K₂ ≤ 10`, every `mask₁ : Nat`, and every `mask₂ < 2 ^ K₂` (`262144` two-sided boundary
patterns for each `L_slab ≥ 670` and alignment), `etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂`
enters an aligned `InEtherWallAt` rung by tick `t ≤ 664`. -/
theorem etherSandwich_self_locks
    {w : List Bool} {j0 s K₁ L_slab K₂ mask₁ mask₂ : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hK₁ : K₁ ≤ 8) (hL : 670 ≤ L_slab) (hK₂ : K₂ ≤ 10) (hm₂ : mask₂ < 2 ^ K₂) :
    ∃ j0' s' d' t : Nat,
      aligned w j0' s' = true ∧ t ≤ 664 ∧
      InEtherWallAt j0' s' d' (t % 4)
        (winDrv w (widthAt j0' d') (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) t) := by
  by_cases hdiff : ∃ p : Nat, 1 ≤ p ∧ p ≤ K₁ ∧ mask₁.testBit (p - 1) ≠ ether (j0 + p) s
  · have h670 : 670 ≤ K₁ + L_slab := by omega
    obtain ⟨j0', s', d', t, hal', _, ht, hwall⟩ :=
      etherSandwich_non_ether_nearWall_locks_all_outer (L_slab := L_slab)
        hmem hK₁ h670 K₂ mask₁ mask₂ hdiff
    exact ⟨j0', s', d', t, hal', ht, hwall⟩
  · have hpure : ∀ p : Nat, 1 ≤ p → p ≤ K₁ → mask₁.testBit (p - 1) = ether (j0 + p) s := by
      intro p hp1 hpK
      cases hne : decide (mask₁.testBit (p - 1) = ether (j0 + p) s)
      · exact False.elim (hdiff ⟨p, hp1, hpK, of_decide_eq_false hne⟩)
      · exact of_decide_eq_true hne
    have h67 : 67 ≤ K₁ + L_slab := by omega
    obtain ⟨delta, _, hwall⟩ :=
      etherSandwich_pure_nearWall_locks_ten_bit (L_slab := L_slab) (mask₁ := mask₁)
        hmem hpure h67 hK₂ hm₂
    exact ⟨j0, s, ((K₁ + L_slab) - 67) / 7 + delta, 475,
      aligned_mem_canonicalAlignmentsP4_sw hmem, by decide, hwall⟩

/-- Every two-boundary Period-4 ether sandwich `etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂`
(`(w, j0, s) ∈ canonicalAlignmentsP4`, `K₁ ≤ 8`, `670 ≤ L_slab`, `K₂ ≤ 10`, `mask₂ < 2 ^ K₂`)
locks white-time column `1` of `drv (wordAt w)` to period `4` from tick `664` onward. -/
theorem etherSandwich_white_col1_locked
    {w : List Bool} {j0 s K₁ L_slab K₂ mask₁ mask₂ : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hK₁ : K₁ ≤ 8) (hL : 670 ≤ L_slab) (hK₂ : K₂ ≤ 10) (hm₂ : mask₂ < 2 ^ K₂) :
    ∀ t : Nat, 664 ≤ t → wordAt w t = false →
      drv (wordAt w) (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) (t + 4) 1 =
        drv (wordAt w) (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) t 1 := by
  obtain ⟨j0', s', d', t₀, hal', ht₀, hentry⟩ :=
    etherSandwich_self_locks hmem hK₁ hL hK₂ hm₂
  intro t ht hwt
  have hlock := (col1_white_locked_at hal' d' t₀
    (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) hentry).2 1 (by decide) t (by omega) hwt
  simpa using hlock

/-- Unbounded-outer-defect white-time column-`1` locking whenever `1 .. K₁` differs from pure
`(j0, s)` ether (`K₁ ≤ 8`, `670 ≤ K₁ + L_slab`, arbitrary `K₂, mask₂ ∈ ℕ`). -/
theorem etherSandwich_non_ether_nearWall_white_col1_locked
    {w : List Bool} {j0 s K₁ L_slab : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hK₁ : K₁ ≤ 8) (hL : 670 ≤ K₁ + L_slab)
    (K₂ mask₁ mask₂ : Nat)
    (hdiff : ∃ p : Nat, 1 ≤ p ∧ p ≤ K₁ ∧ mask₁.testBit (p - 1) ≠ ether (j0 + p) s) :
    ∀ t : Nat, 664 ≤ t → wordAt w t = false →
      drv (wordAt w) (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) (t + 4) 1 =
        drv (wordAt w) (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) t 1 := by
  obtain ⟨j0', s', d', t₀, hal', _, ht₀, hentry⟩ :=
    etherSandwich_non_ether_nearWall_locks_all_outer hmem hK₁ hL K₂ mask₁ mask₂ hdiff
  intro t ht hwt
  have hlock := (col1_white_locked_at hal' d' t₀
    (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) hentry).2 1 (by decide) t (by omega) hwt
  simpa using hlock

/-- Under `∀ u, center (T + u) = wordAt w u`, the singleton slice `eastRow T` (`∀ T ∈ ℕ`) never
equals any two-boundary Period-4 ether sandwich `etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂`
(`(w, j0, s) ∈ canonicalAlignmentsP4`, `K₁ ≤ 8`, `670 ≤ L_slab`, `K₂ ≤ 10`, `mask₂ < 2 ^ K₂`). -/
theorem singleton_eastRow_ne_etherSandwich
    {T : Nat} {w : List Bool} {j0 s K₁ L_slab K₂ mask₁ mask₂ : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hc : ∀ u : Nat, center (T + u) = wordAt w u)
    (hK₁ : K₁ ≤ 8) (hL : 670 ≤ L_slab) (hK₂ : K₂ ≤ 10) (hm₂ : mask₂ < 2 ^ K₂) :
    eastRow T ≠ etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂ := by
  intro heq
  refine singleton_never_locks_white_col1_period_four hc ⟨664, 1, by decide, fun t ht hwt => ?_⟩
  rw [heq, Nat.mul_one]
  exact etherSandwich_white_col1_locked hmem hK₁ hL hK₂ hm₂ t ht hwt

/-- Unbounded-outer-defect singleton exclusion (`∀ K₂, mask₂ ∈ ℕ`) whenever `1 .. K₁` differs from
pure `(j0, s)` ether (`K₁ ≤ 8`, `670 ≤ K₁ + L_slab`). -/
theorem singleton_eastRow_ne_etherSandwich_unbounded_outer
    {T : Nat} {w : List Bool} {j0 s K₁ L_slab : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hc : ∀ u : Nat, center (T + u) = wordAt w u)
    (hK₁ : K₁ ≤ 8) (hL : 670 ≤ K₁ + L_slab)
    (K₂ mask₁ mask₂ : Nat)
    (hdiff : ∃ p : Nat, 1 ≤ p ∧ p ≤ K₁ ∧ mask₁.testBit (p - 1) ≠ ether (j0 + p) s) :
    eastRow T ≠ etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂ := by
  intro heq
  refine singleton_never_locks_white_col1_period_four hc ⟨664, 1, by decide, fun t ht hwt => ?_⟩
  rw [heq, Nat.mul_one]
  exact etherSandwich_non_ether_nearWall_white_col1_locked hmem hK₁ hL K₂ mask₁ mask₂ hdiff t ht hwt

/-- Time-shifted period-multiple singleton exclusion (`∀ T, m ∈ ℕ`): on positive columns `p ≥ 1`,
`drv (wordAt w) (eastRow T) (4 * m)` never agrees across all `p ≥ 1` with any two-boundary Period-4
ether sandwich `etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂` (`K₁ ≤ 8`, `670 ≤ L_slab`,
`K₂ ≤ 10`, `mask₂ < 2 ^ K₂`). -/
theorem singleton_drv_mul4_eastRow_ne_etherSandwich
    {T : Nat} {w : List Bool} {j0 s K₁ L_slab K₂ mask₁ mask₂ : Nat}
    (hmem : (w, j0, s) ∈ canonicalAlignmentsP4)
    (hc : ∀ u : Nat, center (T + u) = wordAt w u)
    (m : Nat) (hK₁ : K₁ ≤ 8) (hL : 670 ≤ L_slab) (hK₂ : K₂ ≤ 10) (hm₂ : mask₂ < 2 ^ K₂) :
    ¬ ∀ p : Nat, 1 ≤ p →
      drv (wordAt w) (eastRow T) (4 * m) p =
        etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂ p := by
  intro hall
  have hdrv_eq : ∀ t p : Nat,
      drv (wordAt w) (drv (wordAt w) (eastRow T) (4 * m)) t p =
        drv (wordAt w) (etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) t p := by
    intro t
    induction t with
    | zero =>
      intro p
      cases p with
      | zero => rw [drv_col0, drv_col0]
      | succ q =>
        rw [drv_init _ _ (q + 1) (by omega), drv_init _ _ (q + 1) (by omega)]
        exact hall (q + 1) (by omega)
    | succ t ih =>
      intro p
      cases p with
      | zero => rw [drv_col0, drv_col0]
      | succ q =>
        show rule (drv _ _ t q) (drv _ _ t (q + 1)) (drv _ _ t (q + 2)) =
             rule (drv _ _ t q) (drv _ _ t (q + 1)) (drv _ _ t (q + 2))
        rw [ih q, ih (q + 1), ih (q + 2)]
  refine singleton_never_locks_white_col1_period_four hc
    ⟨4 * m + 664, 1, by decide, fun t ht hwt => ?_⟩
  let u := t - 4 * m
  have hu_ge : 664 ≤ u := by dsimp [u]; omega
  have hwu : wordAt w u = false := by
    have hw_eq : wordAt w (4 * m + u) = wordAt w u := by
      unfold wordAt; rw [show (4 * m + u) % 4 = u % 4 by omega]
    rw [← hw_eq, show 4 * m + u = t by dsimp [u]; omega]
    exact hwt
  rw [Nat.mul_one, show t + 4 = 4 * m + (u + 4) by dsimp [u]; omega,
      drv_mul4_add w (eastRow T) m (u + 4) 1]
  conv => rhs; rw [show t = 4 * m + u by dsimp [u]; omega, drv_mul4_add w (eastRow T) m u 1]
  rw [hdrv_eq (u + 4) 1, hdrv_eq u 1]
  exact etherSandwich_white_col1_locked hmem hK₁ hL hK₂ hm₂ u hu_ge hwu

/-- All-transient Least-Period-4 lift: whenever `center` has least period `4` from `T₀`, there
exist `w ∈ [w0001, w0011, w0111]` and `T ∈ [T₀, T₀ + 3]` with `∀ u, center (T + u) = wordAt w u`
such that for every `T' ≥ T` with `(T' - T) % 4 = 0`, `eastRow T'` never equals any two-boundary
Period-4 ether sandwich (`K₁ ≤ 8`, `670 ≤ L_slab`, `K₂ ≤ 10`, `mask₂ < 2 ^ K₂`), nor any sandwich
with non-ether near-wall prefix (`K₁ ≤ 8`, `670 ≤ K₁ + L_slab`) and unbounded outer defect width
`K₂ ∈ ℕ`. -/
theorem singleton_least_period_four_eastRow_ne_etherSandwich {T₀ : Nat}
    (hper4 : ∀ t : Nat, T₀ ≤ t → center (t + 4) = center t)
    (hnot2 : ¬ ∀ t : Nat, T₀ ≤ t → center (t + 2) = center t) :
    ∃ w : List Bool, ∃ T : Nat,
      w ∈ [w0001, w0011, w0111] ∧ T₀ ≤ T ∧ T ≤ T₀ + 3 ∧
      (∀ u : Nat, center (T + u) = wordAt w u) ∧
      (∀ T' j0 s K₁ L_slab K₂ mask₁ mask₂ : Nat,
        T ≤ T' → (T' - T) % 4 = 0 →
        (w, j0, s) ∈ canonicalAlignmentsP4 →
        K₁ ≤ 8 → 670 ≤ L_slab → K₂ ≤ 10 → mask₂ < 2 ^ K₂ →
        eastRow T' ≠ etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) ∧
      (∀ T' j0 s K₁ L_slab K₂ mask₁ mask₂ : Nat,
        T ≤ T' → (T' - T) % 4 = 0 →
        (w, j0, s) ∈ canonicalAlignmentsP4 →
        K₁ ≤ 8 → 670 ≤ K₁ + L_slab →
        (∃ p : Nat, 1 ≤ p ∧ p ≤ K₁ ∧ mask₁.testBit (p - 1) ≠ ether (j0 + p) s) →
        eastRow T' ≠ etherSandwich j0 s K₁ L_slab K₂ mask₁ mask₂) := by
  obtain ⟨w, T, hw, hlo, hhi, hc, _⟩ :=
    singleton_least_period_four_never_enters_tower_all_d hper4 hnot2
  have hshift : ∀ T' : Nat, T ≤ T' → (T' - T) % 4 = 0 →
      ∀ u : Nat, center (T' + u) = wordAt w u := by
    intro T' hge hmod u
    rw [show T' + u = T + ((T' - T) + u) by omega, hc ((T' - T) + u)]
    unfold wordAt
    rw [show ((T' - T) + u) % 4 = u % 4 by omega]
  refine ⟨w, T, hw, hlo, hhi, hc, ?_, ?_⟩
  · intro T' j0 s K₁ L_slab K₂ mask₁ mask₂ hge hmod hmem hK₁ hL hK₂ hm₂
    exact singleton_eastRow_ne_etherSandwich hmem (hshift T' hge hmod) hK₁ hL hK₂ hm₂
  · intro T' j0 s K₁ L_slab K₂ mask₁ mask₂ hge hmod hmem hK₁ hL hdiff
    exact singleton_eastRow_ne_etherSandwich_unbounded_outer hmem (hshift T' hge hmod)
      hK₁ hL K₂ mask₁ mask₂ hdiff

end Ruliology.CellularAutomata.Rule30PeriodFourTwoBoundarySandwich