module

public import Ruliology.CellularAutomata.Rule30PeriodThreeEntry

/-!
# Rule 30: sharp white-prefix cutoffs and all-`K` period-3 trap entry across arbitrary tails

`Rule30PeriodThreeEntry.finite_enters_001` and `finite_enters_011` prove that every right half `R`
white beyond `D` enters the least period-3 gate trap (`trap001` of 1,195 14-bit windows, or
`trap011` of 691 14-bit windows) at every gate tick from `3 D + 170` (resp. `3 D + 820`) on, while
`enters_or_constant_001` and `enters_or_constant_011` establish a trap-entry-or-constant-gates
dichotomy for arbitrary support. This module resolves that dichotomy to uniform, position- and
tail-independent trap entry for every right half with at most `K` black cells (`∀ K : Nat`) on an
explicit initial prefix, together with sharp zero-cell white-prefix cutoffs across all phases:

1. Sharp white-prefix cutoffs across all phases `φ : Nat`:
   * `white_prefix_enters_trap001` and `white_prefix_cut001_sharp`: white on `1..17`, `1..16`,
     `1..15` (for `φ % 3 = 0, 1, 2`) forces `InTrap trap001` at gate tick `4, 3, 2` and every gate
     tick `t ≥ whitePrefixTick001 φ` via `Rule30PeriodThreeEntry.stays_001`, whereas a single black
     cell at `17, 16, 15` is white on `1..16`, `1..15`, `1..14` and fails `InTrap trap001` at tick
     `4, 3, 2` (checked in the kernel via `decide +kernel` over the 18-bit / 17-bit / 16-bit causal
     cones).
   * `white_prefix_enters_trap011` and `white_prefix_cut011_sharp`: white on `1..21`, `1..20`,
     `1..22` (for `φ % 3 = 0, 1, 2`) forces `InTrap trap011` at gate tick `9, 8, 10` and every gate
     tick `t ≥ whitePrefixTick011 φ` via `Rule30PeriodThreeEntry.stays_011`, whereas a single black
     cell at `21, 20, 22` is white on `1..20`, `1..19`, `1..21` and fails `InTrap trap011` at tick
     `9, 8, 10` (checked in the kernel via `decide +kernel` over the 23-bit / 22-bit / 24-bit causal
     cones).

2. All-`K` (`∀ K : Nat`) position- and tail-independent period-3 trap entry via pigeonhole and
   causal light-cone agreement (adding no finite checks of its own beyond `Rule30PeriodThreeEntry`):
   * Define `gapCut001 0 = 0`, `gapCut001 (j + 1) = 3 * gapCut001 j + 186` (`= 93 * (3 ^ (j + 1) - 1)`),
     so `prefixCut001 K = gapCut001 (K + 1) = 279 * (3 ^ K - 1) + 186` and
     `horizon001 K = 3 * gapCut001 K + 172 = 279 * (3 ^ K - 1) + 172`; and beside `011`,
     `gapCut011 0 = 0`, `gapCut011 (j + 1) = 3 * gapCut011 j + 836` (`= 418 * (3 ^ (j + 1) - 1)`), so
     `prefixCut011 K = gapCut011 (K + 1) = 1254 * (3 ^ K - 1) + 836` and
     `horizon011 K = 3 * gapCut011 K + 822 = 1254 * (3 ^ K - 1) + 822`.
   * If `R` has at most `K` black cells in `1 .. B_{K+1}`, then among the `K + 1` disjoint intervals
     `(B_0, B_1], ..., (B_K, B_{K+1}]` at least one interval `(B_j, B_{j+1}]` (`0 ≤ j ≤ K`) is
     entirely white. Truncating `R` beyond `B_j` gives a finite half that enters `trap001` (resp.
     `trap011`) at a gate tick `t₀ ≤ 3 * B_j + 172` (resp. `3 * B'_j + 822`) by
     `Rule30PeriodThreeEntry.finite_enters_001` (resp. `finite_enters_011`). Because the 14 trap
     cells at tick `t₀` depend only on initial right-half cells `1 .. 14 + t₀` and
     `14 + t₀ ≤ 3 * B_j + 186 = B_{j+1}` (resp. `3 * B'_j + 836 = B'_{j+1}`), `R` agrees with its
     truncation on the entire causal cone and enters the trap at `t₀ ≤ horizon001 K` (resp.
     `horizon011 K`), remaining in the trap at every later gate tick by `stays_001` (resp.
     `stays_011`).
   * Deduces bounded-prefix arbitrary-tail trap entry (`atMostKPrefix_enters_trap001`,
     `atMostKPrefix_enters_trap011`), whole-half `≤ K` black-cell trap entry
     (`atMostK_enters_trap001`, `atMostK_enters_trap011`), gate run, gap, and forbidden-word
     corollaries (`atMostKPrefix_runs_001`, `atMostK_runs_001`, `atMostKPrefix_avoids_001`,
     `atMostK_avoids_001`, `atMostKPrefix_gaps_011`, `atMostK_gaps_011`,
     `atMostKPrefix_avoids_011`, `atMostK_avoids_011`), and `T`-independent whole-line `IsR30`
     coupling (`isR30_atMostKPrefix_enters_trap001`, `isR30_atMostKPrefix_enters_trap011`).
     Unlike the west-coupled slope-1 theorems in `Rule30PeriodThreeCoupled001` and
     `Rule30PeriodThreeCoupledEntry` (which assume finite west support and impose no east-half
     constraint, yielding `T + 65` and `T + 461` for the single-cell seed), the `IsR30` coupling
     here needs no west finiteness and achieves a `T`-independent horizon under the added east
     prefix weight hypothesis.

`Rule30PeriodThreeEntry.Left001`, `Left011`, eventual period 3 of the center column, and Rule 30
Prize Problems 1 to 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeMultiCellCones

open Rule30Jen Rule30Ether Rule30EtherThree Rule30DrivenPrefix
open Rule30PeriodThreeEntry Rule30PeriodThreeEntryTables

/-! ## Section 1: Sharp white-prefix cutoffs across all phases -/

/-- White-prefix length forcing `trap001` at gate tick `4, 3, 2` (`17, 16, 15`). -/
def whitePrefixCut001 (φ : Nat) : Nat :=
  match φ % 3 with
  | 0 => 17
  | 1 => 16
  | _ => 15

/-- Gate tick at which a white prefix of length `whitePrefixCut001 φ` enters `trap001` (`4, 3, 2`). -/
def whitePrefixTick001 (φ : Nat) : Nat :=
  match φ % 3 with
  | 0 => 4
  | 1 => 3
  | _ => 2

/-- White-prefix length forcing `trap011` at gate tick `9, 8, 10` (`21, 20, 22`). -/
def whitePrefixCut011 (φ : Nat) : Nat :=
  match φ % 3 with
  | 0 => 21
  | 1 => 20
  | _ => 22

/-- Gate tick at which a white prefix of length `whitePrefixCut011 φ` enters `trap011` (`9, 8, 10`). -/
def whitePrefixTick011 (φ : Nat) : Nat :=
  match φ % 3 with
  | 0 => 9
  | 1 => 8
  | _ => 10

private def evolve (w : List Bool) (φ : Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => step (wordAt3 w (t + φ)) (evolve w φ t x)

private theorem half_mod3 (w : List Bool) (R : Nat → Bool) (φ : Nat) :
    half w R φ = half w R (φ % 3) := by
  unfold half
  have hdrv : (fun t => wordAt3 w (t + φ)) = (fun t => wordAt3 w (t + φ % 3)) := by
    funext t
    unfold wordAt3
    congr 1
    omega
  rw [hdrv]

private theorem fits_evolve (w : List Bool) (R : Nat → Bool) (φ : Nat) :
    ∀ t L x, Fits (half w R φ) 0 x (L + t) → Fits (half w R φ) t (evolve w φ t x) L
  | 0, _, _, h => h
  | t + 1, L, x, h => by
    have ih := fits_evolve w R φ t (L + 1) x (by rw [show L + 1 + t = L + (t + 1) by omega]; exact h)
    exact fits_step (half_isR30 w R φ) (half_zero w R φ t) ih

private theorem code_eq_evolve_mod {w : List Bool} {R : Nat → Bool} {φ t x : Nat}
    (h : ∀ j, j < 14 + t → x.testBit j = R (j + 1)) :
    code (half w R φ) t 14 = evolve w (φ % 3) t x % 2 ^ 14 := by
  rw [half_mod3]
  have hfit0 : Fits (half w R (φ % 3)) 0 x (14 + t) := by
    intro j hj
    rw [half, drv_init _ _ _ (by omega)]
    exact h j hj
  exact (code_of_fits (fits_evolve w R (φ % 3) t 14 x hfit0) (Nat.le_refl 14)).symm

private theorem testBit_one_shiftLeft (k i : Nat) :
    (1 <<< k).testBit i = decide (k = i) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

private theorem trap001_stays_from {R : Nat → Bool} {φ t0 t : Nat}
    (ht0 : (t0 + φ) % 3 = 1) (hin : InTrap trap001 (half w001 R φ) t0)
    (hle : t0 ≤ t) (ht : (t + φ) % 3 = 1) :
    InTrap trap001 (half w001 R φ) t := by
  have heq : t0 + 3 * ((t - t0) / 3) = t := by omega
  rw [← heq]
  exact stays_001 ht0 hin ((t - t0) / 3)

private theorem trap011_stays_from {R : Nat → Bool} {φ t0 t : Nat}
    (ht0 : (t0 + φ) % 3 = 0) (hin : InTrap trap011 (half w011 R φ) t0)
    (hle : t0 ≤ t) (ht : (t + φ) % 3 = 0) :
    InTrap trap011 (half w011 R φ) t := by
  have heq : t0 + 3 * ((t - t0) / 3) = t := by omega
  rw [← heq]
  exact stays_011 ht0 hin ((t - t0) / 3)

private theorem white001_checks :
    evolve w001 0 4 0 % 2 ^ 14 ∈ trap001 ∧
    evolve w001 0 4 (1 <<< 17) % 2 ^ 14 ∈ trap001 ∧
    evolve w001 1 3 0 % 2 ^ 14 ∈ trap001 ∧
    evolve w001 1 3 (1 <<< 16) % 2 ^ 14 ∈ trap001 ∧
    evolve w001 2 2 0 % 2 ^ 14 ∈ trap001 ∧
    evolve w001 2 2 (1 <<< 15) % 2 ^ 14 ∈ trap001 := by
  decide +kernel

private theorem white011_checks :
    (evolve w011 0 9 0 % 2 ^ 14 ∈ trap011 ∧
     evolve w011 0 9 (1 <<< 21) % 2 ^ 14 ∈ trap011 ∧
     evolve w011 0 9 (1 <<< 22) % 2 ^ 14 ∈ trap011 ∧
     evolve w011 0 9 ((1 <<< 21) ||| (1 <<< 22)) % 2 ^ 14 ∈ trap011) ∧
    (evolve w011 1 8 0 % 2 ^ 14 ∈ trap011 ∧
     evolve w011 1 8 (1 <<< 20) % 2 ^ 14 ∈ trap011 ∧
     evolve w011 1 8 (1 <<< 21) % 2 ^ 14 ∈ trap011 ∧
     evolve w011 1 8 ((1 <<< 20) ||| (1 <<< 21)) % 2 ^ 14 ∈ trap011) ∧
    (evolve w011 2 10 0 % 2 ^ 14 ∈ trap011 ∧
     evolve w011 2 10 (1 <<< 22) % 2 ^ 14 ∈ trap011 ∧
     evolve w011 2 10 (1 <<< 23) % 2 ^ 14 ∈ trap011 ∧
     evolve w011 2 10 ((1 <<< 22) ||| (1 <<< 23)) % 2 ^ 14 ∈ trap011) := by
  decide +kernel

private theorem sharp001_checks :
    evolve w001 0 4 (1 <<< 16) % 2 ^ 14 ∉ trap001 ∧
    evolve w001 1 3 (1 <<< 15) % 2 ^ 14 ∉ trap001 ∧
    evolve w001 2 2 (1 <<< 14) % 2 ^ 14 ∉ trap001 := by
  decide +kernel

private theorem sharp011_checks :
    evolve w011 0 9 (1 <<< 20) % 2 ^ 14 ∉ trap011 ∧
    evolve w011 1 8 (1 <<< 19) % 2 ^ 14 ∉ trap011 ∧
    evolve w011 2 10 (1 <<< 21) % 2 ^ 14 ∉ trap011 := by
  decide +kernel

private theorem white001_branch {R : Nat → Bool} {φ phi0 K t : Nat}
    (hφ : φ % 3 = phi0) (ht : 14 + t = K + 1)
    (hw : ∀ p, 1 ≤ p → p ≤ K → R p = false)
    (h0 : evolve w001 phi0 t 0 % 2 ^ 14 ∈ trap001)
    (h1 : evolve w001 phi0 t (1 <<< K) % 2 ^ 14 ∈ trap001) :
    InTrap trap001 (half w001 R φ) t := by
  unfold InTrap
  cases hlast : R (K + 1)
  · rw [code_eq_evolve_mod (x := 0) (fun j hj => by
      by_cases hK : j < K
      · rw [hw (j + 1) (by omega) (by omega)]; simp
      · have hjK : j = K := by omega
        subst hjK; simpa using hlast.symm), hφ]
    exact h0
  · rw [code_eq_evolve_mod (x := 1 <<< K) (fun j hj => by
      rw [testBit_one_shiftLeft]
      by_cases hK : j < K
      · rw [hw (j + 1) (by omega) (by omega)]; simp [show K ≠ j by omega]
      · have hjK : j = K := by omega
        subst hjK; simpa using hlast.symm), hφ]
    exact h1

private theorem white011_branch {R : Nat → Bool} {φ phi0 K t : Nat}
    (hφ : φ % 3 = phi0) (ht : 14 + t = K + 2)
    (hw : ∀ p, 1 ≤ p → p ≤ K → R p = false)
    (h00 : evolve w011 phi0 t 0 % 2 ^ 14 ∈ trap011)
    (h10 : evolve w011 phi0 t (1 <<< K) % 2 ^ 14 ∈ trap011)
    (h01 : evolve w011 phi0 t (1 <<< (K + 1)) % 2 ^ 14 ∈ trap011)
    (h11 : evolve w011 phi0 t ((1 <<< K) ||| (1 <<< (K + 1))) % 2 ^ 14 ∈ trap011) :
    InTrap trap011 (half w011 R φ) t := by
  unfold InTrap
  cases hb1 : R (K + 1) <;> cases hb2 : R (K + 2)
  · rw [code_eq_evolve_mod (x := 0) (fun j hj => by
      by_cases hK : j < K
      · rw [hw (j + 1) (by omega) (by omega)]; simp
      · rcases (by omega : j = K ∨ j = K + 1) with rfl | rfl <;> simp [hb1, hb2]), hφ]
    exact h00
  · rw [code_eq_evolve_mod (x := 1 <<< (K + 1)) (fun j hj => by
      rw [testBit_one_shiftLeft]
      by_cases hK : j < K
      · rw [hw (j + 1) (by omega) (by omega)]; simp [show K + 1 ≠ j by omega]
      · rcases (by omega : j = K ∨ j = K + 1) with rfl | rfl
        · simp [hb1]
        · simp [hb2]), hφ]
    exact h01
  · rw [code_eq_evolve_mod (x := 1 <<< K) (fun j hj => by
      rw [testBit_one_shiftLeft]
      by_cases hK : j < K
      · rw [hw (j + 1) (by omega) (by omega)]; simp [show K ≠ j by omega]
      · rcases (by omega : j = K ∨ j = K + 1) with rfl | rfl
        · simp [hb1]
        · simp [hb2]), hφ]
    exact h10
  · rw [code_eq_evolve_mod (x := (1 <<< K) ||| (1 <<< (K + 1))) (fun j hj => by
      rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
      by_cases hK : j < K
      · rw [hw (j + 1) (by omega) (by omega)]
        simp [show K ≠ j by omega, show K + 1 ≠ j by omega]
      · rcases (by omega : j = K ∨ j = K + 1) with rfl | rfl
        · simp [hb1]
        · simp [hb2]), hφ]
    exact h11

/-- Any right half that is white on `1 .. whitePrefixCut001 φ` (`17, 16, 15`) enters `trap001` at
`whitePrefixTick001 φ` (`4, 3, 2`) and stays in `trap001` at every gate tick
`t ≥ whitePrefixTick001 φ` (in particular every gate tick `t ≥ 4`), regardless of its tail. -/
theorem white_prefix_enters_trap001 (R : Nat → Bool) (φ : Nat)
    (hw : ∀ p, 1 ≤ p → p ≤ whitePrefixCut001 φ → R p = false) :
    InTrap trap001 (half w001 R φ) (whitePrefixTick001 φ) ∧
    ∀ t, whitePrefixTick001 φ ≤ t → (t + φ) % 3 = 1 → InTrap trap001 (half w001 R φ) t := by
  have h1 : InTrap trap001 (half w001 R φ) (whitePrefixTick001 φ) := by
    rcases (by omega : φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2) with hφ | hφ | hφ
    · simp only [whitePrefixCut001, whitePrefixTick001, hφ] at hw ⊢
      exact white001_branch hφ rfl hw white001_checks.1 white001_checks.2.1
    · simp only [whitePrefixCut001, whitePrefixTick001, hφ] at hw ⊢
      exact white001_branch hφ rfl hw white001_checks.2.2.1 white001_checks.2.2.2.1
    · simp only [whitePrefixCut001, whitePrefixTick001, hφ] at hw ⊢
      exact white001_branch hφ rfl hw white001_checks.2.2.2.2.1 white001_checks.2.2.2.2.2
  refine ⟨h1, fun t hle ht => ?_⟩
  have hgt : (whitePrefixTick001 φ + φ) % 3 = 1 := by
    rcases (by omega : φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2) with h | h | h <;>
      simp [whitePrefixTick001, h] <;> omega
  exact trap001_stays_from hgt h1 hle ht

/-- Any right half that is white on `1 .. whitePrefixCut011 φ` (`21, 20, 22`) enters `trap011` at
`whitePrefixTick011 φ` (`9, 8, 10`) and stays in `trap011` at every gate tick
`t ≥ whitePrefixTick011 φ` (in particular every gate tick `t ≥ 10`), regardless of its tail. -/
theorem white_prefix_enters_trap011 (R : Nat → Bool) (φ : Nat)
    (hw : ∀ p, 1 ≤ p → p ≤ whitePrefixCut011 φ → R p = false) :
    InTrap trap011 (half w011 R φ) (whitePrefixTick011 φ) ∧
    ∀ t, whitePrefixTick011 φ ≤ t → (t + φ) % 3 = 0 → InTrap trap011 (half w011 R φ) t := by
  have h1 : InTrap trap011 (half w011 R φ) (whitePrefixTick011 φ) := by
    rcases (by omega : φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2) with hφ | hφ | hφ
    · simp only [whitePrefixCut011, whitePrefixTick011, hφ] at hw ⊢
      exact white011_branch hφ rfl hw white011_checks.1.1 white011_checks.1.2.1
        white011_checks.1.2.2.1 white011_checks.1.2.2.2
    · simp only [whitePrefixCut011, whitePrefixTick011, hφ] at hw ⊢
      exact white011_branch hφ rfl hw white011_checks.2.1.1 white011_checks.2.1.2.1
        white011_checks.2.1.2.2.1 white011_checks.2.1.2.2.2
    · simp only [whitePrefixCut011, whitePrefixTick011, hφ] at hw ⊢
      exact white011_branch hφ rfl hw white011_checks.2.2.1 white011_checks.2.2.2.1
        white011_checks.2.2.2.2.1 white011_checks.2.2.2.2.2
  refine ⟨h1, fun t hle ht => ?_⟩
  have hgt : (whitePrefixTick011 φ + φ) % 3 = 0 := by
    rcases (by omega : φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2) with h | h | h <;>
      simp [whitePrefixTick011, h] <;> omega
  exact trap011_stays_from hgt h1 hle ht

private theorem code_singleBlack_eq (w : List Bool) (p0 φ t : Nat) (hp0 : 1 ≤ p0) :
    code (half w (fun p => decide (p = p0)) φ) t 14 =
    evolve w (φ % 3) t (1 <<< (p0 - 1)) % 2 ^ 14 :=
  code_eq_evolve_mod fun j _ => by
    rw [testBit_one_shiftLeft]
    by_cases h : p0 - 1 = j <;> simp [h] <;> omega

/-- Exact sharpness of `whitePrefixCut001`: for every phase `φ`, a single black cell at
`whitePrefixCut001 φ` (`17, 16, 15`) is white on `1 .. whitePrefixCut001 φ - 1` yet fails
`InTrap trap001` at `whitePrefixTick001 φ` (`4, 3, 2`). -/
theorem white_prefix_cut001_sharp (φ : Nat) :
    ∃ R : Nat → Bool,
      (∀ p, 1 ≤ p → p < whitePrefixCut001 φ → R p = false) ∧
      ¬ InTrap trap001 (half w001 R φ) (whitePrefixTick001 φ) := by
  refine ⟨fun p => decide (p = whitePrefixCut001 φ), fun p _ hp => by simp; omega, ?_⟩
  intro hin
  unfold InTrap at hin
  have hpos : 1 ≤ whitePrefixCut001 φ := by
    rcases (by omega : φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2) with h | h | h <;>
      simp [whitePrefixCut001, h]
  rw [code_singleBlack_eq w001 (whitePrefixCut001 φ) φ (whitePrefixTick001 φ) hpos] at hin
  rcases (by omega : φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2) with hφ | hφ | hφ
  · simp only [whitePrefixCut001, whitePrefixTick001, hφ] at hin
    exact sharp001_checks.1 hin
  · simp only [whitePrefixCut001, whitePrefixTick001, hφ] at hin
    exact sharp001_checks.2.1 hin
  · simp only [whitePrefixCut001, whitePrefixTick001, hφ] at hin
    exact sharp001_checks.2.2 hin

/-- Exact sharpness of `whitePrefixCut011`: for every phase `φ`, a single black cell at
`whitePrefixCut011 φ` (`21, 20, 22`) is white on `1 .. whitePrefixCut011 φ - 1` yet fails
`InTrap trap011` at `whitePrefixTick011 φ` (`9, 8, 10`). -/
theorem white_prefix_cut011_sharp (φ : Nat) :
    ∃ R : Nat → Bool,
      (∀ p, 1 ≤ p → p < whitePrefixCut011 φ → R p = false) ∧
      ¬ InTrap trap011 (half w011 R φ) (whitePrefixTick011 φ) := by
  refine ⟨fun p => decide (p = whitePrefixCut011 φ), fun p _ hp => by simp; omega, ?_⟩
  intro hin
  unfold InTrap at hin
  have hpos : 1 ≤ whitePrefixCut011 φ := by
    rcases (by omega : φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2) with h | h | h <;>
      simp [whitePrefixCut011, h]
  rw [code_singleBlack_eq w011 (whitePrefixCut011 φ) φ (whitePrefixTick011 φ) hpos] at hin
  rcases (by omega : φ % 3 = 0 ∨ φ % 3 = 1 ∨ φ % 3 = 2) with hφ | hφ | hφ
  · simp only [whitePrefixCut011, whitePrefixTick011, hφ] at hin
    exact sharp011_checks.1 hin
  · simp only [whitePrefixCut011, whitePrefixTick011, hφ] at hin
    exact sharp011_checks.2.1 hin
  · simp only [whitePrefixCut011, whitePrefixTick011, hφ] at hin
    exact sharp011_checks.2.2 hin

/-! ## Section 2: All-`K` gap-cutoff period-3 trap entry across arbitrary tails -/

/-- Number of black cells of `R` among positions `1 .. M`. -/
def countBlack (R : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => countBlack R M + if R (M + 1) then 1 else 0

/-- `R` has at most `K` black cells among positions `1 .. M` (arbitrary tail beyond `M`). -/
def AtMostKBlackPrefix (K M : Nat) (R : Nat → Bool) : Prop :=
  countBlack R M ≤ K

/-- `R` has at most `K` black cells among all positive positions `1 ≤ p` (no position cap). -/
def AtMostKBlackPos (K : Nat) (R : Nat → Bool) : Prop :=
  ∀ M, countBlack R M ≤ K

private theorem countBlack_mono (R : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    countBlack R a ≤ countBlack R b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (by omega)
      simp only [countBlack]
      omega

theorem atMostKBlackPrefix_of_pos {K : Nat} {R : Nat → Bool} (h : AtMostKBlackPos K R) (M : Nat) :
    AtMostKBlackPrefix K M R :=
  h M

theorem atMostKBlackPrefix_mono {K M1 M2 : Nat} {R : Nat → Bool}
    (hle : M1 ≤ M2) (h : AtMostKBlackPrefix K M2 R) :
    AtMostKBlackPrefix K M1 R :=
  Nat.le_trans (countBlack_mono R hle) h

private theorem filter_le_mono (L : List Nat) (M : Nat) :
    (L.filter (fun x => decide (x ≤ M))).length ≤
    (L.filter (fun x => decide (x ≤ M + 1))).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter]
    by_cases h1 : a ≤ M
    · have h2 : a ≤ M + 1 := by omega
      simp [h1, h2]; exact ih
    · by_cases h2 : a ≤ M + 1 <;> simp [h1, h2] <;> omega

private theorem filter_le_succ_of_mem {L : List Nat} {M : Nat} (h : M + 1 ∈ L) :
    (L.filter (fun x => decide (x ≤ M))).length + 1 ≤
    (L.filter (fun x => decide (x ≤ M + 1))).length := by
  induction L with
  | nil => cases h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp only [List.filter, show ¬ (M + 1 ≤ M) by omega, decide_false,
        Nat.le_refl, decide_true, List.length_cons]
      have := filter_le_mono t M
      omega
    · have ih' := ih ht
      simp only [List.filter]
      by_cases h1 : a ≤ M
      · have h2 : a ≤ M + 1 := by omega
        simp [h1, h2]; omega
      · by_cases h2 : a ≤ M + 1 <;> simp [h1, h2] <;> omega

private theorem countBlack_le_filter_length {R : Nat → Bool} {L : List Nat} :
    ∀ M, (∀ p, 1 ≤ p → p ≤ M → R p = true → p ∈ L) →
      countBlack R M ≤ (L.filter (fun x => decide (x ≤ M))).length
  | 0, _ => Nat.zero_le _
  | M + 1, hcov => by
    have ih := countBlack_le_filter_length M (fun p h1 h2 hr => hcov p h1 (by omega) hr)
    simp only [countBlack]
    cases hr : R (M + 1)
    · have hm := filter_le_mono L M
      simp; omega
    · have hmem : M + 1 ∈ L := hcov (M + 1) (by omega) (Nat.le_refl _) hr
      have hinc := filter_le_succ_of_mem hmem
      simp; omega

/-- Any list of at most `K` positions covering all black cells of `R` in `1 .. M` certifies
`AtMostKBlackPrefix K M R`. -/
theorem atMostKBlackPrefix_of_cover {K M : Nat} {R : Nat → Bool} {L : List Nat}
    (hlen : L.length ≤ K) (hcov : ∀ p, 1 ≤ p → p ≤ M → R p = true → p ∈ L) :
    AtMostKBlackPrefix K M R :=
  Nat.le_trans (countBlack_le_filter_length M hcov)
    (Nat.le_trans (List.length_filter_le _ _) hlen)

/-- Any list of at most `K` positions covering all positive black cells of `R` certifies
`AtMostKBlackPos K R`. -/
theorem atMostKBlackPos_of_cover {K : Nat} {R : Nat → Bool} {L : List Nat}
    (hlen : L.length ≤ K) (hcov : ∀ p, 1 ≤ p → R p = true → p ∈ L) :
    AtMostKBlackPos K R :=
  fun _ => atMostKBlackPrefix_of_cover hlen (fun p h1 _ hr => hcov p h1 hr)

private theorem white_on_interval_of_countBlack_eq {R : Nat → Bool} {a b : Nat}
    (hab : a ≤ b) (heq : countBlack R a = countBlack R b) :
    ∀ p, a < p → p ≤ b → R p = false := by
  induction b with
  | zero => intro p ha hp; omega
  | succ b ih =>
    intro p ha hp
    have hle1 : countBlack R a ≤ countBlack R b := countBlack_mono R (by omega)
    have hstep : countBlack R (b + 1) = countBlack R b + if R (b + 1) then 1 else 0 := rfl
    rcases Nat.eq_or_lt_of_le hp with rfl | hlt
    · cases hr : R (b + 1)
      · rfl
      · rw [hr] at hstep; simp at hstep; omega
    · exact ih (by omega) (by omega) p ha (by omega)

/-- Pigeonhole on `K + 1` disjoint intervals `(B 0, B 1], ..., (B K, B (K + 1)]`: at most `K` black
cells in `1 .. B (K + 1)` leaves at least one interval entirely white. -/
private theorem exists_white_gap (R : Nat → Bool) (B : Nat → Nat)
    (hmono : ∀ j, B j ≤ B (j + 1)) :
    ∀ K, countBlack R (B (K + 1)) ≤ K →
      ∃ j, j ≤ K ∧ ∀ p, B j < p → p ≤ B (j + 1) → R p = false
  | 0, h => by
    have h01 : countBlack R (B 0) ≤ countBlack R (B (0 + 1)) := countBlack_mono R (hmono 0)
    exact ⟨0, Nat.le_refl 0, white_on_interval_of_countBlack_eq (hmono 0) (by omega)⟩
  | K + 1, h => by
    have hle : countBlack R (B (K + 1)) ≤ countBlack R (B (K + 1 + 1)) :=
      countBlack_mono R (hmono (K + 1))
    by_cases heq : countBlack R (B (K + 1)) = countBlack R (B (K + 1 + 1))
    · exact ⟨K + 1, Nat.le_refl _, white_on_interval_of_countBlack_eq (hmono (K + 1)) heq⟩
    · obtain ⟨j, hj, hw⟩ := exists_white_gap R B hmono K (by omega)
      exact ⟨j, by omega, hw⟩

/-- Causal light-cone agreement for a driven right half: cells `1 .. W` at tick `t` depend only on
initial right-half cells `1 .. W + t`. -/
private theorem drv_agree_prefix (c R1 R2 : Nat → Bool) :
    ∀ t W, (∀ p, 1 ≤ p → p ≤ W + t → R1 p = R2 p) →
      ∀ p, 1 ≤ p → p ≤ W → drv c R1 t p = drv c R2 t p
  | 0, W, h, p, hp1, hpW => by
    rw [drv_init _ _ _ hp1, drv_init _ _ _ hp1]
    exact h p hp1 (by omega)
  | t + 1, W, h, p, hp1, hpW => by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [drv_isR30 c R1 t q, drv_isR30 c R2 t q]
    have ih := drv_agree_prefix c R1 R2 t (W + 1) (fun r hr1 hr2 => h r hr1 (by omega))
    rw [ih (q + 1) (by omega) (by omega), ih (q + 2) (by omega) (by omega)]
    cases q with
    | zero => rw [drv_col0, drv_col0]
    | succ q' => rw [ih (q' + 1) (by omega) (by omega)]

private theorem inTrap_of_agree_prefix {w : List Bool} {trap : List Nat} {R1 R2 : Nat → Bool}
    {φ t : Nat} (h : ∀ p, 1 ≤ p → p ≤ 14 + t → R1 p = R2 p)
    (hin : InTrap trap (half w R1 φ) t) :
    InTrap trap (half w R2 φ) t := by
  unfold InTrap code at *
  rw [Rule30Ether.seg_congr 14 (fun j => half w R2 φ t (j + 1)) (fun j => half w R1 φ t (j + 1))
    (fun i hi => (drv_agree_prefix _ R1 R2 t 14 h (i + 1) (by omega) (by omega)).symm)]
  exact hin

/-- A single white gap `(D, 3 * D + 186]` forces entry into `trap001` at a gate tick
`t₀ ≤ 3 * D + 172` and persistence for every gate tick `t ≥ 3 * D + 172`, regardless of the tail
beyond `3 * D + 186`. -/
theorem white_gap_enters_trap001 {R : Nat → Bool} {D : Nat} (φ : Nat)
    (hgap : ∀ p, D < p → p ≤ 3 * D + 186 → R p = false) :
    (∃ t0, t0 ≤ 3 * D + 172 ∧ (t0 + φ) % 3 = 1 ∧ InTrap trap001 (half w001 R φ) t0) ∧
    (∀ t, 3 * D + 172 ≤ t → (t + φ) % 3 = 1 → InTrap trap001 (half w001 R φ) t) := by
  let Rcut : Nat → Bool := fun p => if p ≤ D then R p else false
  let base := 3 * D + 170
  let t0 := base + (4 - (base + φ) % 3) % 3
  have ht0_lo : 3 * D + 170 ≤ t0 := by dsimp [t0, base]; omega
  have ht0_hi : t0 ≤ 3 * D + 172 := by dsimp [t0, base]; omega
  have ht0_gate : (t0 + φ) % 3 = 1 := by dsimp [t0, base]; omega
  have hfin : ∀ p, D < p → Rcut p = false := fun p hp => by
    dsimp [Rcut]; rw [ite_eq_right (by omega)]
  have hin_cut : InTrap trap001 (half w001 Rcut φ) t0 :=
    finite_enters_001 hfin ht0_gate ht0_lo
  have hagree : ∀ p, 1 ≤ p → p ≤ 14 + t0 → Rcut p = R p := by
    intro p _ hp
    dsimp [Rcut]
    split
    · rfl
    · rename_i hgt
      exact (hgap p (by omega) (by omega)).symm
  have hin : InTrap trap001 (half w001 R φ) t0 :=
    inTrap_of_agree_prefix hagree hin_cut
  exact ⟨⟨t0, ht0_hi, ht0_gate, hin⟩,
    fun t hle ht => trap001_stays_from ht0_gate hin (by omega) ht⟩

/-- A single white gap `(D, 3 * D + 836]` forces entry into `trap011` at a gate tick
`t₀ ≤ 3 * D + 822` and persistence for every gate tick `t ≥ 3 * D + 822`, regardless of the tail
beyond `3 * D + 836`. -/
theorem white_gap_enters_trap011 {R : Nat → Bool} {D : Nat} (φ : Nat)
    (hgap : ∀ p, D < p → p ≤ 3 * D + 836 → R p = false) :
    (∃ t0, t0 ≤ 3 * D + 822 ∧ (t0 + φ) % 3 = 0 ∧ InTrap trap011 (half w011 R φ) t0) ∧
    (∀ t, 3 * D + 822 ≤ t → (t + φ) % 3 = 0 → InTrap trap011 (half w011 R φ) t) := by
  let Rcut : Nat → Bool := fun p => if p ≤ D then R p else false
  let base := 3 * D + 820
  let t0 := base + (3 - (base + φ) % 3) % 3
  have ht0_lo : 3 * D + 820 ≤ t0 := by dsimp [t0, base]; omega
  have ht0_hi : t0 ≤ 3 * D + 822 := by dsimp [t0, base]; omega
  have ht0_gate : (t0 + φ) % 3 = 0 := by dsimp [t0, base]; omega
  have hfin : ∀ p, D < p → Rcut p = false := fun p hp => by
    dsimp [Rcut]; rw [ite_eq_right (by omega)]
  have hin_cut : InTrap trap011 (half w011 Rcut φ) t0 :=
    finite_enters_011 hfin ht0_gate ht0_lo
  have hagree : ∀ p, 1 ≤ p → p ≤ 14 + t0 → Rcut p = R p := by
    intro p _ hp
    dsimp [Rcut]
    split
    · rfl
    · rename_i hgt
      exact (hgap p (by omega) (by omega)).symm
  have hin : InTrap trap011 (half w011 R φ) t0 :=
    inTrap_of_agree_prefix hagree hin_cut
  exact ⟨⟨t0, ht0_hi, ht0_gate, hin⟩,
    fun t hle ht => trap011_stays_from ht0_gate hin (by omega) ht⟩

/-- Gap-cutoff sequence `B_0 = 0`, `B_{j+1} = 3 * B_j + 186 = 93 * (3 ^ (j + 1) - 1)` beside `001`. -/
def gapCut001 : Nat → Nat
  | 0 => 0
  | j + 1 => 3 * gapCut001 j + 186

/-- Prefix length `B_{K+1} = 279 * (3 ^ K - 1) + 186` for at most `K` black cells beside `001`. -/
def prefixCut001 (K : Nat) : Nat := gapCut001 (K + 1)

/-- Uniform gate-tick entry horizon `3 * B_K + 172 = 279 * (3 ^ K - 1) + 172` beside `001`. -/
def horizon001 (K : Nat) : Nat := 3 * gapCut001 K + 172

/-- Gap-cutoff sequence `B'_0 = 0`, `B'_{j+1} = 3 * B'_j + 836 = 418 * (3 ^ (j + 1) - 1)` beside `011`. -/
def gapCut011 : Nat → Nat
  | 0 => 0
  | j + 1 => 3 * gapCut011 j + 836

/-- Prefix length `B'_{K+1} = 1254 * (3 ^ K - 1) + 836` for at most `K` black cells beside `011`. -/
def prefixCut011 (K : Nat) : Nat := gapCut011 (K + 1)

/-- Uniform gate-tick entry horizon `3 * B'_K + 822 = 1254 * (3 ^ K - 1) + 822` beside `011`. -/
def horizon011 (K : Nat) : Nat := 3 * gapCut011 K + 822

private theorem three_pow_pos (n : Nat) : 1 ≤ 3 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => rw [Nat.pow_succ]; omega

theorem gapCut001_closed : ∀ j, gapCut001 j = 93 * (3 ^ j - 1)
  | 0 => rfl
  | j + 1 => by
    rw [gapCut001, gapCut001_closed j, Nat.pow_succ]
    have hpos := three_pow_pos j
    omega

theorem prefixCut001_closed (K : Nat) : prefixCut001 K = 279 * (3 ^ K - 1) + 186 := by
  unfold prefixCut001
  rw [gapCut001, gapCut001_closed K]
  omega

theorem horizon001_closed (K : Nat) : horizon001 K = 279 * (3 ^ K - 1) + 172 := by
  unfold horizon001
  rw [gapCut001_closed K]
  omega

theorem gapCut011_closed : ∀ j, gapCut011 j = 418 * (3 ^ j - 1)
  | 0 => rfl
  | j + 1 => by
    rw [gapCut011, gapCut011_closed j, Nat.pow_succ]
    have hpos := three_pow_pos j
    omega

theorem prefixCut011_closed (K : Nat) : prefixCut011 K = 1254 * (3 ^ K - 1) + 836 := by
  unfold prefixCut011
  rw [gapCut011, gapCut011_closed K]
  omega

theorem horizon011_closed (K : Nat) : horizon011 K = 1254 * (3 ^ K - 1) + 822 := by
  unfold horizon011
  rw [gapCut011_closed K]
  omega

private theorem gapCut001_mono {a b : Nat} (h : a ≤ b) : gapCut001 a ≤ gapCut001 b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (by omega)
      simp only [gapCut001]
      omega

private theorem gapCut011_mono {a b : Nat} (h : a ≤ b) : gapCut011 a ≤ gapCut011 b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (by omega)
      simp only [gapCut011]
      omega

/-- For every `K : Nat`, every right half with at most `K` black cells on `1 .. prefixCut001 K`
(`279 * (3 ^ K - 1) + 186`, arbitrary infinite tail beyond) enters `trap001` at a gate tick
`t₀ ≤ horizon001 K` (`279 * (3 ^ K - 1) + 172`) and remains in `trap001` at every gate tick
`t ≥ horizon001 K`. -/
theorem atMostKPrefix_enters_trap001 (K : Nat) (R : Nat → Bool) (φ : Nat)
    (hK : AtMostKBlackPrefix K (prefixCut001 K) R) :
    (∃ t0, t0 ≤ horizon001 K ∧ (t0 + φ) % 3 = 1 ∧ InTrap trap001 (half w001 R φ) t0) ∧
    (∀ t, horizon001 K ≤ t → (t + φ) % 3 = 1 → InTrap trap001 (half w001 R φ) t) := by
  obtain ⟨j, hj, hgap⟩ :=
    exists_white_gap R gapCut001 (fun i => by simp only [gapCut001]; omega) K hK
  obtain ⟨⟨t0, ht0, hgt0, hin⟩, _⟩ := white_gap_enters_trap001 (D := gapCut001 j) φ hgap
  have hB : gapCut001 j ≤ gapCut001 K := gapCut001_mono hj
  have ht0_le : t0 ≤ horizon001 K := by unfold horizon001; omega
  exact ⟨⟨t0, ht0_le, hgt0, hin⟩,
    fun t ht hgt => trap001_stays_from hgt0 hin (by omega) hgt⟩

/-- For every `K : Nat`, every right half with at most `K` black cells anywhere in `1 .. ∞` enters
`trap001` by tick `horizon001 K` and remains in `trap001` at every gate tick `t ≥ horizon001 K`,
independent of black-cell positions. -/
theorem atMostK_enters_trap001 (K : Nat) (R : Nat → Bool) (φ : Nat)
    (hK : AtMostKBlackPos K R) :
    (∃ t0, t0 ≤ horizon001 K ∧ (t0 + φ) % 3 = 1 ∧ InTrap trap001 (half w001 R φ) t0) ∧
    (∀ t, horizon001 K ≤ t → (t + φ) % 3 = 1 → InTrap trap001 (half w001 R φ) t) :=
  atMostKPrefix_enters_trap001 K R φ (atMostKBlackPrefix_of_pos hK (prefixCut001 K))

/-- For every `K : Nat`, every right half with at most `K` black cells on `1 .. prefixCut011 K`
(`1254 * (3 ^ K - 1) + 836`, arbitrary infinite tail beyond) enters `trap011` at a gate tick
`t₀ ≤ horizon011 K` (`1254 * (3 ^ K - 1) + 822`) and remains in `trap011` at every gate tick
`t ≥ horizon011 K`. -/
theorem atMostKPrefix_enters_trap011 (K : Nat) (R : Nat → Bool) (φ : Nat)
    (hK : AtMostKBlackPrefix K (prefixCut011 K) R) :
    (∃ t0, t0 ≤ horizon011 K ∧ (t0 + φ) % 3 = 0 ∧ InTrap trap011 (half w011 R φ) t0) ∧
    (∀ t, horizon011 K ≤ t → (t + φ) % 3 = 0 → InTrap trap011 (half w011 R φ) t) := by
  obtain ⟨j, hj, hgap⟩ :=
    exists_white_gap R gapCut011 (fun i => by simp only [gapCut011]; omega) K hK
  obtain ⟨⟨t0, ht0, hgt0, hin⟩, _⟩ := white_gap_enters_trap011 (D := gapCut011 j) φ hgap
  have hB : gapCut011 j ≤ gapCut011 K := gapCut011_mono hj
  have ht0_le : t0 ≤ horizon011 K := by unfold horizon011; omega
  exact ⟨⟨t0, ht0_le, hgt0, hin⟩,
    fun t ht hgt => trap011_stays_from hgt0 hin (by omega) hgt⟩

/-- For every `K : Nat`, every right half with at most `K` black cells anywhere in `1 .. ∞` enters
`trap011` by tick `horizon011 K` and remains in `trap011` at every gate tick `t ≥ horizon011 K`,
independent of black-cell positions. -/
theorem atMostK_enters_trap011 (K : Nat) (R : Nat → Bool) (φ : Nat)
    (hK : AtMostKBlackPos K R) :
    (∃ t0, t0 ≤ horizon011 K ∧ (t0 + φ) % 3 = 0 ∧ InTrap trap011 (half w011 R φ) t0) ∧
    (∀ t, horizon011 K ≤ t → (t + φ) % 3 = 0 → InTrap trap011 (half w011 R φ) t) :=
  atMostKPrefix_enters_trap011 K R φ (atMostKBlackPrefix_of_pos hK (prefixCut011 K))

/-! ## Section 3: Uniform gate-trace corollaries and `T`-independent `IsR30` coupling -/

/-- Gate-run corollary for `001` under `AtMostKBlackPrefix K (prefixCut001 K)`: from any gate tick
`t ≥ horizon001 K`, every color change starts a run of 2 to 4 black readings or 3 to 5 white
readings. -/
theorem atMostKPrefix_runs_001 {K : Nat} {R : Nat → Bool}
    (hK : AtMostKBlackPrefix K (prefixCut001 K) R)
    {φ t : Nat} (hle : horizon001 K ≤ t) (ht : (t + φ) % 3 = 1) (i : Nat)
    (change : gate (half w001 R φ) t (i + 1) ≠ gate (half w001 R φ) t i) :
    ∃ r, (if gate (half w001 R φ) t (i + 1) then 2 ≤ r ∧ r ≤ 4 else 3 ≤ r ∧ r ≤ 5) ∧
      (∀ k, k < r → gate (half w001 R φ) t (i + 1 + k) = gate (half w001 R φ) t (i + 1)) ∧
      gate (half w001 R φ) t (i + 1 + r) ≠ gate (half w001 R φ) t (i + 1) :=
  runs_001 ht ((atMostKPrefix_enters_trap001 K R φ hK).2 t hle ht) i change

/-- Gate-run corollary for `001` under `AtMostKBlackPos K`. -/
theorem atMostK_runs_001 {K : Nat} {R : Nat → Bool} (hK : AtMostKBlackPos K R)
    {φ t : Nat} (hle : horizon001 K ≤ t) (ht : (t + φ) % 3 = 1) (i : Nat)
    (change : gate (half w001 R φ) t (i + 1) ≠ gate (half w001 R φ) t i) :
    ∃ r, (if gate (half w001 R φ) t (i + 1) then 2 ≤ r ∧ r ≤ 4 else 3 ≤ r ∧ r ≤ 5) ∧
      (∀ k, k < r → gate (half w001 R φ) t (i + 1 + k) = gate (half w001 R φ) t (i + 1)) ∧
      gate (half w001 R φ) t (i + 1 + r) ≠ gate (half w001 R φ) t (i + 1) :=
  atMostKPrefix_runs_001 (atMostKBlackPrefix_of_pos hK (prefixCut001 K)) hle ht i change

/-- Forbidden-word corollary for `001` under `AtMostKBlackPrefix K (prefixCut001 K)`. -/
theorem atMostKPrefix_avoids_001 {K : Nat} {R : Nat → Bool}
    (hK : AtMostKBlackPrefix K (prefixCut001 K) R)
    {φ t : Nat} (hle : horizon001 K ≤ t) (ht : (t + φ) % 3 = 1) {v : List Bool}
    (hv : v ∈ words001) (i : Nat) : ¬ Spells (gate (half w001 R φ) t) i v :=
  avoids_001 ht ((atMostKPrefix_enters_trap001 K R φ hK).2 t hle ht) hv i

/-- Forbidden-word corollary for `001` under `AtMostKBlackPos K`. -/
theorem atMostK_avoids_001 {K : Nat} {R : Nat → Bool} (hK : AtMostKBlackPos K R)
    {φ t : Nat} (hle : horizon001 K ≤ t) (ht : (t + φ) % 3 = 1) {v : List Bool}
    (hv : v ∈ words001) (i : Nat) : ¬ Spells (gate (half w001 R φ) t) i v :=
  atMostKPrefix_avoids_001 (atMostKBlackPrefix_of_pos hK (prefixCut001 K)) hle ht hv i

/-- Gate-gap corollary for `011` under `AtMostKBlackPrefix K (prefixCut011 K)`: from any gate tick
`t ≥ horizon011 K`, after any white reading at index `i ≥ 6`, the next white reading arrives 3 or
6 to 17 steps later. -/
theorem atMostKPrefix_gaps_011 {K : Nat} {R : Nat → Bool}
    (hK : AtMostKBlackPrefix K (prefixCut011 K) R)
    {φ t : Nat} (hle : horizon011 K ≤ t) (ht : (t + φ) % 3 = 0) (i : Nat)
    (hi : 6 ≤ i) (white : gate (half w011 R φ) t i = false) :
    ∃ g, (g = 3 ∨ 6 ≤ g ∧ g ≤ 17) ∧
      gate (half w011 R φ) t (i + g) = false ∧
      ∀ k, 0 < k → k < g → gate (half w011 R φ) t (i + k) = true :=
  gaps_011 ht ((atMostKPrefix_enters_trap011 K R φ hK).2 t hle ht) i hi white

/-- Gate-gap corollary for `011` under `AtMostKBlackPos K`. -/
theorem atMostK_gaps_011 {K : Nat} {R : Nat → Bool} (hK : AtMostKBlackPos K R)
    {φ t : Nat} (hle : horizon011 K ≤ t) (ht : (t + φ) % 3 = 0) (i : Nat)
    (hi : 6 ≤ i) (white : gate (half w011 R φ) t i = false) :
    ∃ g, (g = 3 ∨ 6 ≤ g ∧ g ≤ 17) ∧
      gate (half w011 R φ) t (i + g) = false ∧
      ∀ k, 0 < k → k < g → gate (half w011 R φ) t (i + k) = true :=
  atMostKPrefix_gaps_011 (atMostKBlackPrefix_of_pos hK (prefixCut011 K)) hle ht i hi white

/-- Forbidden-word corollary for `011` under `AtMostKBlackPrefix K (prefixCut011 K)`. -/
theorem atMostKPrefix_avoids_011 {K : Nat} {R : Nat → Bool}
    (hK : AtMostKBlackPrefix K (prefixCut011 K) R)
    {φ t : Nat} (hle : horizon011 K ≤ t) (ht : (t + φ) % 3 = 0) {v : List Bool}
    (hv : v ∈ words011) (i : Nat) : ¬ Spells (gate (half w011 R φ) t) i v :=
  avoids_011 ht ((atMostKPrefix_enters_trap011 K R φ hK).2 t hle ht) hv i

/-- Forbidden-word corollary for `011` under `AtMostKBlackPos K`. -/
theorem atMostK_avoids_011 {K : Nat} {R : Nat → Bool} (hK : AtMostKBlackPos K R)
    {φ t : Nat} (hle : horizon011 K ≤ t) (ht : (t + φ) % 3 = 0) {v : List Bool}
    (hv : v ∈ words011) (i : Nat) : ¬ Spells (gate (half w011 R φ) t) i v :=
  atMostKPrefix_avoids_011 (atMostKBlackPrefix_of_pos hK (prefixCut011 K)) hle ht hv i

/-- `T`-independent whole-line `IsR30` coupling beside `001`: for any `K : Nat`, `IsR30 F`, age `T`,
phase `φ`, and `N ≥ horizon001 K` with `(N + φ) % 3 = 1`, if column `0` follows `w001` from `T` for
`N` ticks and row `T` has at most `K` black cells on `1 .. prefixCut001 K` (arbitrary tail beyond),
then `F` is in `trap001` at tick `T + N`. -/
theorem isR30_atMostKPrefix_enters_trap001 {K : Nat} {F : Nat → Nat → Bool}
    (hF : IsR30 F) {T φ N : Nat}
    (hR : AtMostKBlackPrefix K (prefixCut001 K) (fun p => F T p))
    (clock : ∀ j, j < N → F (T + j) 0 = wordAt3 w001 (j + φ))
    (hN : (N + φ) % 3 = 1) (late : horizon001 K ≤ N) :
    InTrap trap001 F (T + N) := by
  refine trap_congr (fun p => ?_)
    ((atMostKPrefix_enters_trap001 K (fun p => F T p) φ hR).2 N late hN)
  exact agree hF (c := fun j => wordAt3 w001 (j + φ)) clock N (Nat.le_refl N) p

/-- `T`-independent whole-line `IsR30` coupling beside `011`: for any `K : Nat`, `IsR30 F`, age `T`,
phase `φ`, and `N ≥ horizon011 K` with `(N + φ) % 3 = 0`, if column `0` follows `w011` from `T` for
`N` ticks and row `T` has at most `K` black cells on `1 .. prefixCut011 K` (arbitrary tail beyond),
then `F` is in `trap011` at tick `T + N`. -/
theorem isR30_atMostKPrefix_enters_trap011 {K : Nat} {F : Nat → Nat → Bool}
    (hF : IsR30 F) {T φ N : Nat}
    (hR : AtMostKBlackPrefix K (prefixCut011 K) (fun p => F T p))
    (clock : ∀ j, j < N → F (T + j) 0 = wordAt3 w011 (j + φ))
    (hN : (N + φ) % 3 = 0) (late : horizon011 K ≤ N) :
    InTrap trap011 F (T + N) := by
  refine trap_congr (fun p => ?_)
    ((atMostKPrefix_enters_trap011 K (fun p => F T p) φ hR).2 N late hN)
  exact agree hF (c := fun j => wordAt3 w011 (j + φ)) clock N (Nat.le_refl N) p

end Ruliology.CellularAutomata.Rule30PeriodThreeMultiCellCones
