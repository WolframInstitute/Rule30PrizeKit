module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30DiagonalWords

/-!
# Chiral ray realizability, upper-band sparse exclusions, and glider rings

Establishes three directional rigidity and realizability results on bi-infinite Rule 30 evolutions
`Rule30Realization.evol`:

1. `universal_left_cone_realizability`: extending the existence part of
   `Rule30Realization.column_realizable_unique` at
   slope `0` (compare `Rule30SubluminalRealization` for strobed
   eastward tracks), every non-increasing discrete staircase path `x₀` with
   `x₀ (t + 1) ∈ {x₀ t, x₀ t - 1}` and every initial right half `R` on `p > x₀ 0` realize every
   binary sequence `w : Nat → Bool` at every tick `t : Nat`, specializing to every
   rational slope `-a / q ∈ [-1, 0]` (`0 < q`, `a ≤ q`).
2. `upper_band_forbids_sparse_period_p`: for every `p ≥ 3`, every rational slope `a / q` with
   `0 < q`, `a ≤ q`, and `(p + 3) * (q - a) < q` (that is `a / q ∈ (1 - 1 / (p + 3), 1]`,
   covering `(5/6, 1]` for `p = 3` and `(6/7, 1]` for `p = 4`), every offset `b : Int`, transient
   `T`, and rotation `rot`, no bi-infinite evolution `evol x` can eventually emit either
   `0^{p-1} 1` (`sparseWord0 p`) or `1^{p-1} 0` (`sparseWord1 p`) along `t ↦ (a * t + b) / q`.
3. `glider_rings_and_slope_one_non_periodic`: constructs explicit spatially periodic glider-ring
   evolutions `evol x` realizing an infinite all-black ray at all seven non-negative slopes
   `0/1` (`S = 2`), `1/7` (`S = 58`), `1/4` (`S = 17`), `1/3` (`S = 14`), `2/5` (`S = 28`),
   `1/2` (`S = 5`), and `3/5` (`S = 8`), and proves via `Rule30DiagonalWords.diag_run_white` that
   no spatially periodic configuration (`S > 0`) admits an infinite all-black slope `+1` ray
   (in contrast with the single-seed right edge `Rule30Diagonals.R_zero` and the aperiodic
   light-speed wave of `Rule30MovingWaves` / `Rule30SuperluminalWaves`).

These are structural properties of arbitrary bi-infinite Rule 30 orbits; Rule 30 Prize Problems 1,
2, and 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ChiralRayRigidity

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30DiagonalWords
  (diag diag_run_white)

/-! ### Public predicates and observables -/

/-- A non-increasing discrete staircase path `x₀(t + 1) ∈ {x₀(t), x₀(t) - 1}`. -/
def IsNonIncreasingPath (x₀ : Nat → Int) : Prop :=
  ∀ t : Nat, x₀ (t + 1) = x₀ t ∨ x₀ (t + 1) = x₀ t - 1

/-- Periodic sparse word `0^{p-1} 1` of period `p`. -/
def sparseWord0 (p n : Nat) : Bool :=
  (n % p) == (p - 1)

/-- Periodic sparse word `1^{p-1} 0` of period `p`. -/
def sparseWord1 (p n : Nat) : Bool :=
  !((n % p) == (p - 1))

/-! ### Part 1: Universal left-cone realizability -/

private def leftConeRight (x₀ : Nat → Int) (R : Int → Bool) (w : Nat → Bool) :
    Nat → Int → Bool
  | 0, x => if x == x₀ 0 then w 0 else R x
  | t + 1, x =>
    if x == x₀ (t + 1) then w (t + 1)
    else if x₀ t < x then
      rule (leftConeRight x₀ R w t (x - 1))
           (leftConeRight x₀ R w t x)
           (leftConeRight x₀ R w t (x + 1))
    else false

private def leftConeLeft (x₀ : Nat → Int) (R : Int → Bool) (w : Nat → Bool) :
    Nat → Nat → Bool
  | 0, t => w t
  | k + 1, t =>
    let cur := leftConeLeft x₀ R w k t
    let right := match k with
      | 0 => leftConeRight x₀ R w t (x₀ t + 1)
      | m + 1 => leftConeLeft x₀ R w m t
    let nxt :=
      if x₀ (t + 1) == x₀ t then leftConeLeft x₀ R w k (t + 1)
      else match k with
        | 0 => leftConeRight x₀ R w (t + 1) (x₀ t)
        | m + 1 => leftConeLeft x₀ R w m (t + 1)
    xor nxt (cur || right)

private def leftConeSpacetime (x₀ : Nat → Int) (R : Int → Bool) (w : Nat → Bool)
    (t : Nat) (x : Int) : Bool :=
  if x₀ t ≤ x then leftConeRight x₀ R w t x
  else leftConeLeft x₀ R w (x₀ t - x).toNat t

private theorem leftConeRight_on_path (x₀ : Nat → Int) (R : Int → Bool) (w : Nat → Bool)
    (t : Nat) : leftConeRight x₀ R w t (x₀ t) = w t := by
  cases t with
  | zero => simp [leftConeRight]
  | succ t => simp [leftConeRight]

private theorem leftConeSpacetime_at_sub (x₀ : Nat → Int) (R : Int → Bool) (w : Nat → Bool)
    (t k : Nat) :
    leftConeSpacetime x₀ R w t (x₀ t - (k : Int)) = leftConeLeft x₀ R w k t := by
  cases k with
  | zero =>
    unfold leftConeSpacetime leftConeLeft
    have h0 : x₀ t - ((0 : Nat) : Int) = x₀ t := by omega
    rw [h0]
    simp [leftConeRight_on_path]
  | succ m =>
    unfold leftConeSpacetime
    have hlt : ¬ x₀ t ≤ x₀ t - ((m : Int) + 1) := by omega
    have hsub : (x₀ t - (x₀ t - ((m : Int) + 1))).toNat = m + 1 := by omega
    simp [hlt, hsub]

private theorem leftConeSpacetime_step (x₀ : Nat → Int) (hpath : IsNonIncreasingPath x₀)
    (R : Int → Bool) (w : Nat → Bool) (t : Nat) (x : Int) :
    leftConeSpacetime x₀ R w (t + 1) x =
      rule (leftConeSpacetime x₀ R w t (x - 1))
           (leftConeSpacetime x₀ R w t x)
           (leftConeSpacetime x₀ R w t (x + 1)) := by
  by_cases hgt : x₀ t < x
  · have hge_t : x₀ t ≤ x := by omega
    have hge_l : x₀ t ≤ x - 1 := by omega
    have hge_r : x₀ t ≤ x + 1 := by omega
    have hstep := hpath t
    have hge_nxt : x₀ (t + 1) ≤ x := by omega
    have hne_nxt : (x == x₀ (t + 1)) = false := by
      cases h : (x == x₀ (t + 1))
      · rfl
      · have heq : x = x₀ (t + 1) := by simpa using h
        omega
    simp only [leftConeSpacetime, hge_t, hge_l, hge_r, hge_nxt, ↓reduceIte,
      leftConeRight, hne_nxt, Bool.false_eq_true, hgt]
  · generalize hk : (x₀ t - x).toNat = k
    have hx_eq : x = x₀ t - (k : Int) := by omega
    have hxl_eq : x - 1 = x₀ t - ((k + 1 : Nat) : Int) := by omega
    rw [hxl_eq, leftConeSpacetime_at_sub]
    have hx_val : leftConeSpacetime x₀ R w t x = leftConeLeft x₀ R w k t := by
      rw [hx_eq]; exact leftConeSpacetime_at_sub x₀ R w t k
    rw [hx_val]
    cases k with
    | zero =>
      have hxx : x = x₀ t := by omega
      have hxr : x + 1 = x₀ t + 1 := by omega
      have hge_r : x₀ t ≤ x₀ t + 1 := by omega
      have hxr_val : leftConeSpacetime x₀ R w t (x + 1) = leftConeRight x₀ R w t (x₀ t + 1) := by
        rw [hxr]; unfold leftConeSpacetime; simp [hge_r]
      rw [hxr_val]
      rcases hpath t with hsame | hdec
      · have hbeq : (x₀ (t + 1) == x₀ t) = true := by simp [hsame]
        have hnxt : leftConeSpacetime x₀ R w (t + 1) x = leftConeLeft x₀ R w 0 (t + 1) := by
          rw [hxx, ← hsame]; simpa using leftConeSpacetime_at_sub x₀ R w (t + 1) 0
        rw [hnxt]; simp only [leftConeLeft, hbeq, ↓reduceIte]
        exact (Rule30Realization.xor_xor_cancel _ _).symm
      · have hbeq : (x₀ (t + 1) == x₀ t) = false := by
          cases h : (x₀ (t + 1) == x₀ t)
          · rfl
          · have : x₀ (t + 1) = x₀ t := by simpa using h
            omega
        have hge_n : x₀ (t + 1) ≤ x₀ t := by omega
        have hnxt : leftConeSpacetime x₀ R w (t + 1) x = leftConeRight x₀ R w (t + 1) (x₀ t) := by
          rw [hxx]; unfold leftConeSpacetime; simp [hge_n]
        rw [hnxt]; simp only [leftConeLeft, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact (Rule30Realization.xor_xor_cancel _ _).symm
    | succ m =>
      have hxr : x + 1 = x₀ t - (m : Int) := by omega
      have hxr_val : leftConeSpacetime x₀ R w t (x + 1) = leftConeLeft x₀ R w m t := by
        rw [hxr]; exact leftConeSpacetime_at_sub x₀ R w t m
      rw [hxr_val]
      rcases hpath t with hsame | hdec
      · have hbeq : (x₀ (t + 1) == x₀ t) = true := by simp [hsame]
        have hnxt : leftConeSpacetime x₀ R w (t + 1) x =
            leftConeLeft x₀ R w (m + 1) (t + 1) := by
          rw [hx_eq, ← hsame]; exact leftConeSpacetime_at_sub x₀ R w (t + 1) (m + 1)
        rw [hnxt]; simp only [leftConeLeft, hbeq, ↓reduceIte]
        exact (Rule30Realization.xor_xor_cancel _ _).symm
      · have hbeq : (x₀ (t + 1) == x₀ t) = false := by
          cases h : (x₀ (t + 1) == x₀ t)
          · rfl
          · have : x₀ (t + 1) = x₀ t := by simpa using h
            omega
        have hxx : x = x₀ (t + 1) - (m : Int) := by omega
        have hnxt : leftConeSpacetime x₀ R w (t + 1) x = leftConeLeft x₀ R w m (t + 1) := by
          rw [hxx]; exact leftConeSpacetime_at_sub x₀ R w (t + 1) m
        rw [hnxt]; simp only [leftConeLeft, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact (Rule30Realization.xor_xor_cancel _ _).symm

private theorem evol_eq_of_step {X : Nat → Int → Bool}
    (hX : ∀ t x, X (t + 1) x = rule (X t (x - 1)) (X t x) (X t (x + 1))) :
    ∀ t p, evol (X 0) t p = X t p
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (X 0) t (p - 1)) (evol (X 0) t p) (evol (X 0) t (p + 1)) = X (t + 1) p
    rw [evol_eq_of_step hX t (p - 1), evol_eq_of_step hX t p, evol_eq_of_step hX t (p + 1)]
    exact (hX t p).symm

private theorem rational_nonInc (a q : Nat) (hq : 0 < q) (haq : a ≤ q) (b : Int) :
    IsNonIncreasingPath (fun t => (-(a : Int) * (t : Int) + b) / (q : Int)) := by
  intro t
  dsimp only
  have h1 : -(a : Int) * ((t + 1 : Nat) : Int) + b = (-(a : Int) * (t : Int) + b) - (a : Int) := by
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one]; omega
  rw [h1]
  have hqpos : (0 : Int) < (q : Int) := by omega
  have hle : (-(a : Int) * (t : Int) + b - (a : Int)) / (q : Int) ≤
             (-(a : Int) * (t : Int) + b) / (q : Int) :=
    Int.ediv_le_ediv hqpos (by omega)
  have hge : (-(a : Int) * (t : Int) + b) / (q : Int) - 1 ≤
             (-(a : Int) * (t : Int) + b - (a : Int)) / (q : Int) := by
    have hsub : (-(a : Int) * (t : Int) + b - (q : Int)) / (q : Int) =
                (-(a : Int) * (t : Int) + b) / (q : Int) - 1 := by
      have hrew : -(a : Int) * (t : Int) + b - (q : Int) =
          (-(a : Int) * (t : Int) + b) + -(q : Int) := by omega
      rw [hrew, Int.add_ediv_of_dvd_right ⟨-1, by omega⟩]
      have hdiv : (-(q : Int)) / (q : Int) = -1 := by
        have := Int.mul_ediv_cancel (-1 : Int) (by omega : (q : Int) ≠ 0)
        have hqeq : (-1 : Int) * (q : Int) = -(q : Int) := by omega
        rwa [hqeq] at this
      omega
    have hmono := Int.ediv_le_ediv hqpos (show -(a : Int) * (t : Int) + b - (q : Int) ≤
      -(a : Int) * (t : Int) + b - (a : Int) by omega)
    omega
  omega

/-- Universal left-cone realizability for Rule 30: for every non-increasing discrete staircase path
`x₀` with `x₀ (t + 1) ∈ {x₀ t, x₀ t - 1}`, every initial right half `R : Int → Bool`, and every
binary target `w : Nat → Bool`, there exists `x : Int → Bool` agreeing with `R` on `p > x₀ 0`
such that `evol x t (x₀ t) = w t` for all `t : Nat`; in particular, every rational staircase
`t ↦ (-(a : Int) * t + b) / q` of slope `-a / q ∈ [-1, 0]` (`0 < q`, `a ≤ q`) realizes every
binary target sequence `w`. -/
theorem universal_left_cone_realizability :
    (∀ (x₀ : Nat → Int), IsNonIncreasingPath x₀ → ∀ (R : Int → Bool) (w : Nat → Bool),
      ∃ x : Int → Bool, (∀ p : Int, x₀ 0 < p → x p = R p) ∧ ∀ t : Nat, evol x t (x₀ t) = w t) ∧
    (∀ (a q : Nat), 0 < q → a ≤ q → ∀ (b : Int) (w : Nat → Bool),
      ∃ x : Int → Bool, ∀ t : Nat, evol x t ((-(a : Int) * (t : Int) + b) / (q : Int)) = w t) := by
  have hgen : ∀ (x₀ : Nat → Int), IsNonIncreasingPath x₀ → ∀ (R : Int → Bool) (w : Nat → Bool),
      ∃ x : Int → Bool, (∀ p : Int, x₀ 0 < p → x p = R p) ∧ ∀ t : Nat, evol x t (x₀ t) = w t := by
    intro x₀ hpath R w
    refine ⟨leftConeSpacetime x₀ R w 0, ?_, ?_⟩
    · intro p hp
      have hge : x₀ 0 ≤ p := by omega
      have hne : (p == x₀ 0) = false := by
        cases h : (p == x₀ 0)
        · rfl
        · have : p = x₀ 0 := by simpa using h
          omega
      simp only [leftConeSpacetime, hge, ↓reduceIte, leftConeRight, hne, Bool.false_eq_true]
    · intro t
      rw [evol_eq_of_step (leftConeSpacetime_step x₀ hpath R w)]
      unfold leftConeSpacetime
      simp [leftConeRight_on_path]
  refine ⟨hgen, fun a q hq haq b w => ?_⟩
  obtain ⟨x, _, hreal⟩ := hgen _ (rational_nonInc a q hq haq b) (fun _ => false) w
  exact ⟨x, hreal⟩

/-! ### Part 2: Upper-band exclusion of sparse period-`p` words -/

private def IsNonDecreasingPath (x₀ : Nat → Int) : Prop :=
  ∀ t : Nat, x₀ (t + 1) = x₀ t ∨ x₀ (t + 1) = x₀ t + 1

private theorem nonDec_step_bound {x₀ : Nat → Int} (hp : IsNonDecreasingPath x₀)
    (t L : Nat) :
    (∀ k < L, x₀ (t + k + 1) = x₀ (t + k) + 1) ∨ x₀ (t + L) ≤ x₀ t + (L : Int) - 1 := by
  induction L with
  | zero => left; intro k hk; omega
  | succ L ih =>
    rcases ih with hall | hle
    · rcases hp (t + L) with h0 | h1
      · right
        have hstep : ∀ k ≤ L, x₀ (t + k) = x₀ t + (k : Int) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hm1 := ihm (by omega)
            have hm2 := hall m (by omega)
            have htm : t + (m + 1) = t + m + 1 := by omega
            rw [htm, hm2, hm1]; omega
        have hL := hstep L (Nat.le_refl L)
        have htl : t + (L + 1) = t + L + 1 := by omega
        rw [htl, h0, hL]; omega
      · left
        intro k hk
        by_cases hlt : k < L
        · exact hall k hlt
        · have hkL : k = L := by omega
          subst hkL; exact h1
    · right
      have htl : t + (L + 1) = t + L + 1 := by omega
      rw [htl]
      rcases hp (t + L) with h0 | h1 <;> omega

private theorem nonDec_blocks_bound {x₀ : Nat → Int} (T L m : Nat)
    (hno : ∀ i < m, x₀ (T + (i + 1) * L) ≤ x₀ (T + i * L) + (L : Int) - 1) :
    x₀ (T + m * L) ≤ x₀ T + ((m : Int) * ((L : Int) - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun i hi => hno i (by omega))
    have hcur := hno m (by omega)
    have hlin : ((m + 1 : Nat) : Int) * ((L : Int) - 1) =
                (m : Int) * ((L : Int) - 1) + ((L : Int) - 1) := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    rw [hlin]; omega

private theorem exists_rightDiag_segment_of_rise {x₀ : Nat → Int} (hp : IsNonDecreasingPath x₀)
    (T L m : Nat) (hrise : x₀ T + ((m : Int) * ((L : Int) - 1)) < x₀ (T + m * L)) :
    ∃ t₀ : Nat, T ≤ t₀ ∧ ∀ k ≤ L, x₀ (t₀ + k) = x₀ t₀ + (k : Int) := by
  apply Classical.byContradiction
  intro hno_seg
  have hblocks : ∀ i < m, x₀ (T + (i + 1) * L) ≤ x₀ (T + i * L) + (L : Int) - 1 := by
    intro i hi
    rcases nonDec_step_bound hp (T + i * L) L with hall | hle
    · exfalso; apply hno_seg
      refine ⟨T + i * L, by omega, ?_⟩
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hall k (by omega)
        have h3 : T + i * L + (k + 1) = T + i * L + k + 1 := by omega
        rw [h3, h2, h1]; omega
    · have heq : T + i * L + L = T + (i + 1) * L := by
        rw [Nat.succ_mul]; omega
      rwa [heq] at hle
  have hbound := nonDec_blocks_bound T L m hblocks
  omega

private theorem rational_staircase_nonDec (a q : Nat) (hq : 0 < q) (haq : a ≤ q) (b : Int) :
    IsNonDecreasingPath (fun t => ((a : Int) * (t : Int) + b) / (q : Int)) := by
  intro t
  dsimp only
  have hqpos : (0 : Int) < (q : Int) := by omega
  have h1 : (a : Int) * ((t + 1 : Nat) : Int) + b = ((a : Int) * (t : Int) + b) + (a : Int) := by
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one]; omega
  rw [h1]
  have hge := Int.ediv_le_ediv hqpos (show (a : Int) * (t : Int) + b ≤
    (a : Int) * (t : Int) + b + (a : Int) by omega)
  have hle : ((a : Int) * (t : Int) + b + (a : Int)) / (q : Int) ≤
             ((a : Int) * (t : Int) + b) / (q : Int) + 1 := by
    have hadd : ((a : Int) * (t : Int) + b + (q : Int)) / (q : Int) =
                ((a : Int) * (t : Int) + b) / (q : Int) + 1 := by
      rw [Int.add_ediv_of_dvd_right ⟨1, by omega⟩, Int.ediv_self (by omega)]
    have hmono := Int.ediv_le_ediv hqpos (show (a : Int) * (t : Int) + b + (a : Int) ≤
      (a : Int) * (t : Int) + b + (q : Int) by omega)
    omega
  omega

private theorem rational_staircase_rise (a q T L : Nat) (hq : 0 < q) (b : Int) :
    ((a : Int) * ((T + q * L : Nat) : Int) + b) / (q : Int) =
    ((a : Int) * (T : Int) + b) / (q : Int) + ((a * L : Nat) : Int) := by
  have hrew : (a : Int) * ((T + q * L : Nat) : Int) + b =
              ((a : Int) * (T : Int) + b) + ((a * L : Nat) : Int) * (q : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.mul_add]
    have hmul : (a : Int) * ((q : Int) * (L : Int)) = (a : Int) * (L : Int) * (q : Int) := by
      rw [Int.mul_comm (q : Int) (L : Int), Int.mul_assoc]
    rw [hmul]; omega
  rw [hrew, Int.add_ediv_of_dvd_right ⟨((a * L : Nat) : Int), by rw [Int.mul_comm]⟩]
  rw [Int.mul_ediv_cancel _ (by omega : (q : Int) ≠ 0)]

private theorem sparseWord0_has_00100 (p : Nat) (hp : 3 ≤ p) (s : Nat) :
    ∃ j : Nat, j + 4 ≤ p + 3 ∧
      sparseWord0 p (s + j) = false ∧
      sparseWord0 p (s + j + 1) = false ∧
      sparseWord0 p (s + j + 2) = true ∧
      sparseWord0 p (s + j + 3) = false ∧
      sparseWord0 p (s + j + 4) = false := by
  let r := (s + 2) % p
  let j := (p - 1 + p - r) % p
  have hj_lt : j < p := Nat.mod_lt _ (by omega)
  have hmod2 : (s + j + 2) % p = p - 1 := by
    have h1 : (s + j + 2) % p = ((s + 2) % p + j % p) % p := by
      rw [show s + j + 2 = (s + 2) + j by omega, Nat.add_mod]
    rw [h1]
    have hr : r < p := Nat.mod_lt _ (by omega)
    dsimp [r, j]
    rw [Nat.mod_mod]
    have hsum : (s + 2) % p + (p - 1 + p - (s + 2) % p) = p - 1 + p := by omega
    have h2 : ((s + 2) % p + (p - 1 + p - (s + 2) % p) % p) % p =
              ((s + 2) % p + (p - 1 + p - (s + 2) % p)) % p := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod]; symm; rw [Nat.add_mod, Nat.mod_mod]
    rw [h2, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hmod0 : (s + j) % p = p - 3 := by
    have h1 : (s + j + 2) % p = ((s + j) % p + 2) % p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < p)]
    have hlt : (s + j) % p < p := Nat.mod_lt _ (by omega)
    rw [hmod2] at h1
    by_cases hbig : (s + j) % p + 2 < p
    · rw [Nat.mod_eq_of_lt hbig] at h1; omega
    · have hsub : ((s + j) % p + 2) % p = (s + j) % p + 2 - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h1; omega
  have hmod1 : (s + j + 1) % p = p - 2 := by
    have h1 : (s + j + 1) % p = ((s + j) % p + 1) % p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
    rw [h1, hmod0, Nat.mod_eq_of_lt (by omega)]; omega
  have hmod3 : (s + j + 3) % p = 0 := by
    have h1 : (s + j + 3) % p = ((s + j + 2) % p + 1) % p := by
      rw [show s + j + 3 = (s + j + 2) + 1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (by omega : 1 < p)]
    rw [h1, hmod2, show p - 1 + 1 = p by omega, Nat.mod_self]
  have hmod4 : (s + j + 4) % p = 1 := by
    have h1 : (s + j + 4) % p = ((s + j + 3) % p + 1) % p := by
      rw [show s + j + 4 = (s + j + 3) + 1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (by omega : 1 < p)]
    rw [h1, hmod3, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨j, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sparseWord0; rw [hmod0]; simp; omega
  · unfold sparseWord0; rw [hmod1]; simp; omega
  · unfold sparseWord0; simp [hmod2]
  · unfold sparseWord0; rw [hmod3]; simp; omega
  · unfold sparseWord0; rw [hmod4]; simp; omega

/-- Upper-band sparse period-`p` exclusion: for every configuration `x : Int → Bool`, every period
`p ≥ 3`, every rational slope `a / q` satisfying `0 < q`, `a ≤ q`, and `(p + 3) * (q - a) < q`
(equivalently `a / q ∈ (1 - 1 / (p + 3), 1]`, specializing to `001`/`011` on `(5/6, 1]` and
`0001`/`0111` on `(6/7, 1]`), every integer offset `b`, transient `T`, and rotation `rot`, the
staircase reading `t ↦ evol x t (((a : Int) * t + b) / q)` cannot eventually equal either
`sparseWord0 p (t + rot)` or `sparseWord1 p (t + rot)`. -/
theorem upper_band_forbids_sparse_period_p
    (x : Int → Bool) (p a q : Nat) (hp : 3 ≤ p) (hq : 0 < q) (haq : a ≤ q)
    (hslope : (p + 3) * (q - a) < q) (b : Int) (T rot : Nat) :
    (¬ ∀ t : Nat, T ≤ t →
        evol x t (((a : Int) * (t : Int) + b) / (q : Int)) = sparseWord0 p (t + rot)) ∧
    (¬ ∀ t : Nat, T ≤ t →
        evol x t (((a : Int) * (t : Int) + b) / (q : Int)) = sparseWord1 p (t + rot)) := by
  let x₀ : Nat → Int := fun t => ((a : Int) * (t : Int) + b) / (q : Int)
  have hnd : IsNonDecreasingPath x₀ := rational_staircase_nonDec a q hq haq b
  have hrise : x₀ T + ((q : Int) * (((p + 3 : Nat) : Int) - 1)) < x₀ (T + q * (p + 3)) := by
    show ((a : Int) * (T : Int) + b) / (q : Int) + ((q : Int) * (((p + 3 : Nat) : Int) - 1)) <
         ((a : Int) * ((T + q * (p + 3) : Nat) : Int) + b) / (q : Int)
    rw [rational_staircase_rise a q T (p + 3) hq b]
    have hmul : q * (p + 2) < a * (p + 3) := by
      have h2 : (p + 3) * q = (p + 3) * (q - a) + (p + 3) * a := by
        rw [← Nat.mul_add, Nat.sub_add_cancel haq]
      have h3 : q * (p + 2) + q = (p + 3) * q := by
        rw [Nat.mul_comm q (p + 2), show p + 3 = (p + 2) + 1 by omega,
            Nat.add_mul (p + 2) 1 q, Nat.one_mul]
      have h4 : (p + 3) * a = a * (p + 3) := Nat.mul_comm _ _
      omega
    have hcast : ((q * (p + 2) : Nat) : Int) < ((a * (p + 3) : Nat) : Int) := by omega
    have hqeq : (q : Int) * (((p + 3 : Nat) : Int) - 1) = ((q * (p + 2) : Nat) : Int) := by
      have hsub : ((p + 3 : Nat) : Int) - 1 = ((p + 2 : Nat) : Int) := by omega
      rw [hsub, ← Int.natCast_mul]
    rw [hqeq]; omega
  obtain ⟨t₀, ht₀, hseg⟩ := exists_rightDiag_segment_of_rise hnd T (p + 3) q hrise
  obtain ⟨j, hj, hw0, hw1, hw2, hw3, hw4⟩ := sparseWord0_has_00100 p hp (t₀ + rot)
  have hpt : ∀ d ≤ 4, x₀ (t₀ + j + d) = (x₀ t₀ - (t₀ : Int)) + ((t₀ + j + d : Nat) : Int) := by
    intro d hd
    have h := hseg (j + d) (by omega)
    rw [show t₀ + (j + d) = t₀ + j + d by omega] at h
    omega
  constructor
  · intro hper
    apply Rule30DiagonalWords.no_00100 x (x₀ t₀ - (t₀ : Int)) (t₀ + j)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold diag
      have h0 : x₀ (t₀ + j) = (x₀ t₀ - (t₀ : Int)) + ((t₀ + j : Nat) : Int) := by
        simpa [Nat.add_zero] using hpt 0 (by omega)
      rw [← h0, hper (t₀ + j) (by omega)]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0
    · unfold diag
      rw [← hpt 1 (by omega), hper (t₀ + j + 1) (by omega)]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw1
    · unfold diag
      rw [← hpt 2 (by omega), hper (t₀ + j + 2) (by omega)]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw2
    · unfold diag
      rw [← hpt 3 (by omega), hper (t₀ + j + 3) (by omega)]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw3
    · unfold diag
      rw [← hpt 4 (by omega), hper (t₀ + j + 4) (by omega)]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw4
  · intro hper
    apply Rule30DiagonalWords.no_11011 x (x₀ t₀ - (t₀ : Int)) (t₀ + j)
    have hneg : ∀ n, sparseWord1 p n = !(sparseWord0 p n) := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold diag
      have h0 : x₀ (t₀ + j) = (x₀ t₀ - (t₀ : Int)) + ((t₀ + j : Nat) : Int) := by
        simpa [Nat.add_zero] using hpt 0 (by omega)
      rw [← h0, hper (t₀ + j) (by omega), hneg]
      rw [show t₀ + j + rot = t₀ + rot + j by omega, hw0]; rfl
    · unfold diag
      rw [← hpt 1 (by omega), hper (t₀ + j + 1) (by omega), hneg]
      rw [show t₀ + j + 1 + rot = t₀ + rot + j + 1 by omega, hw1]; rfl
    · unfold diag
      rw [← hpt 2 (by omega), hper (t₀ + j + 2) (by omega), hneg]
      rw [show t₀ + j + 2 + rot = t₀ + rot + j + 2 by omega, hw2]; rfl
    · unfold diag
      rw [← hpt 3 (by omega), hper (t₀ + j + 3) (by omega), hneg]
      rw [show t₀ + j + 3 + rot = t₀ + rot + j + 3 by omega, hw3]; rfl
    · unfold diag
      rw [← hpt 4 (by omega), hper (t₀ + j + 4) (by omega), hneg]
      rw [show t₀ + j + 4 + rot = t₀ + rot + j + 4 by omega, hw4]; rfl

/-! ### Part 3: Spatially periodic black-ray glider rings and slope `+1` non-periodicity -/

private def gliderRingStep (S : Nat) (row : List Bool) : List Bool :=
  (List.range S).map fun i =>
    rule (row.getD ((i + S - 1) % S) false) (row.getD i false) (row.getD ((i + 1) % S) false)

private def checkGliderRing (S p q x₀ : Nat) (row0 : List Bool) : Bool :=
  (S > 0) && (q > 0) && (row0.length == S) &&
  (let rQ := Nat.repeat (gliderRingStep S) q row0
   (List.range S).all fun i => rQ.getD ((i + p) % S) false == row0.getD i false) &&
  ((List.range q).all fun r => (Nat.repeat (gliderRingStep S) r row0).getD ((x₀ + (p * r) / q) % S) false)

private theorem gliderRingStep_getD (S : Nat) (row : List Bool) (i : Nat) (hi : i < S) :
    (gliderRingStep S row).getD i false =
      rule (row.getD ((i + S - 1) % S) false) (row.getD i false) (row.getD ((i + 1) % S) false) := by
  unfold gliderRingStep
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi)]
  simp

private def intModNat (x : Int) (S : Nat) : Nat := (x % (S : Int)).toNat

private theorem intModNat_lt (x : Int) (S : Nat) (hS : 0 < S) : intModNat x S < S := by
  unfold intModNat
  have h1 : 0 ≤ x % (S : Int) := Int.emod_nonneg x (by omega)
  have h2 : x % (S : Int) < (S : Int) := Int.emod_lt_of_pos x (by omega)
  omega

private theorem intModNat_add_S (x : Int) (S : Nat) :
    intModNat (x + (S : Int)) S = intModNat x S := by
  unfold intModNat; rw [Int.add_emod_right]

private theorem intModNat_sub_one (x : Int) (S : Nat) (hS : 0 < S) :
    intModNat (x - 1) S = (intModNat x S + S - 1) % S := by
  unfold intModNat
  have h1 : 0 ≤ x % (S : Int) := Int.emod_nonneg x (by omega)
  have h2 : x % (S : Int) < (S : Int) := Int.emod_lt_of_pos x (by omega)
  have h3 : (x - 1) % (S : Int) = (x % (S : Int) + ((S : Int) - 1)) % (S : Int) := by
    have ha : (x - 1) % (S : Int) = (x + ((S : Int) - 1)) % (S : Int) := by
      rw [show x + ((S : Int) - 1) = (x - 1) + (S : Int) by omega, Int.add_emod_right]
    rw [ha, Int.add_emod]
    symm
    rw [Int.add_emod, Int.emod_emod]
  rw [h3]
  have hcast : (((x % (S : Int)).toNat + S - 1 : Nat) : Int) =
               x % (S : Int) + ((S : Int) - 1) := by omega
  rw [← hcast, ← Int.natCast_emod]; rfl

private theorem intModNat_add_one (x : Int) (S : Nat) (hS : 0 < S) :
    intModNat (x + 1) S = (intModNat x S + 1) % S := by
  unfold intModNat
  have h1 : 0 ≤ x % (S : Int) := Int.emod_nonneg x (by omega)
  have h3 : (x + 1) % (S : Int) = (x % (S : Int) + 1) % (S : Int) := by
    rw [Int.add_emod]
    symm
    rw [Int.add_emod, Int.emod_emod]
  rw [h3]
  have hcast : (((x % (S : Int)).toNat + 1 : Nat) : Int) = x % (S : Int) + 1 := by omega
  rw [← hcast, ← Int.natCast_emod]; rfl

private theorem intModNat_sub_p_add_p (x : Int) (p S : Nat) (hS : 0 < S) :
    (intModNat (x - (p : Int)) S + p) % S = intModNat x S := by
  unfold intModNat
  have h1 : 0 ≤ (x - (p : Int)) % (S : Int) := Int.emod_nonneg _ (by omega)
  have h2 : 0 ≤ x % (S : Int) := Int.emod_nonneg _ (by omega)
  have h3 : ((x - (p : Int)) % (S : Int) + (p : Int)) % (S : Int) = x % (S : Int) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod,
        show x - (p : Int) + (p : Int) = x by omega]
  have hcast : ((((x - (p : Int)) % (S : Int)).toNat + p : Nat) : Int) =
               (x - (p : Int)) % (S : Int) + (p : Int) := by omega
  have h4 : (((((x - (p : Int)) % (S : Int)).toNat + p) % S : Nat) : Int) = x % (S : Int) := by
    rw [Int.natCast_emod, hcast, h3]
  omega

private theorem gliderRing_realizes_black_ray (S p q x₀ : Nat) (row0 : List Bool)
    (hchk : checkGliderRing S p q x₀ row0 = true) :
    ∃ x : Int → Bool,
      (∀ t i, evol x t (i + (S : Int)) = evol x t i) ∧
      (∀ t i, evol x (t + q) (i + (p : Int)) = evol x t i) ∧
      (∀ t : Nat, evol x t ((x₀ : Int) + ((p * t / q : Nat) : Int)) = true) := by
  simp only [checkGliderRing, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hS, hq⟩, _⟩, hglider⟩, hray⟩
  let X : Nat → Int → Bool := fun t i =>
    (Nat.repeat (gliderRingStep S) (t % q) row0).getD (intModNat (i - (p : Int) * Int.ofNat (t / q)) S) false
  have hstepX : ∀ t i, X (t + 1) i = rule (X t (i - 1)) (X t i) (X t (i + 1)) := by
    intro t i
    have hr_lt : t % q < q := Nat.mod_lt t hq
    let idx := intModNat (i - (p : Int) * Int.ofNat (t / q)) S
    have hidx : idx < S := intModNat_lt _ S hS
    have hstep := gliderRingStep_getD S (Nat.repeat (gliderRingStep S) (t % q) row0) idx hidx
    change (Nat.repeat (gliderRingStep S) (t % q + 1) row0).getD idx false = _ at hstep
    have hl : intModNat (i - 1 - (p : Int) * Int.ofNat (t / q)) S = (idx + S - 1) % S := by
      rw [show i - 1 - (p : Int) * Int.ofNat (t / q) =
               (i - (p : Int) * Int.ofNat (t / q)) - 1 by omega]
      exact intModNat_sub_one _ S hS
    have hr : intModNat (i + 1 - (p : Int) * Int.ofNat (t / q)) S = (idx + 1) % S := by
      rw [show i + 1 - (p : Int) * Int.ofNat (t / q) =
               (i - (p : Int) * Int.ofNat (t / q)) + 1 by omega]
      exact intModNat_add_one _ S hS
    have hdivmod : t + 1 = q * (t / q) + (t % q + 1) := by
      have := Nat.div_add_mod t q; omega
    by_cases hwrap : t % q + 1 < q
    · have hmod : (t + 1) % q = t % q + 1 := by
        rw [hdivmod, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      have hdiv : (t + 1) / q = t / q := by
        rw [hdivmod, Nat.mul_add_div hq, Nat.div_eq_of_lt hwrap, Nat.add_zero]
      show (Nat.repeat (gliderRingStep S) ((t + 1) % q) row0).getD
        (intModNat (i - (p : Int) * Int.ofNat ((t + 1) / q)) S) false = _
      rw [hmod, hdiv]
      show (Nat.repeat (gliderRingStep S) (t % q + 1) row0).getD idx false =
        rule ((Nat.repeat (gliderRingStep S) (t % q) row0).getD
               (intModNat (i - 1 - (p : Int) * Int.ofNat (t / q)) S) false)
             ((Nat.repeat (gliderRingStep S) (t % q) row0).getD idx false)
             ((Nat.repeat (gliderRingStep S) (t % q) row0).getD
               (intModNat (i + 1 - (p : Int) * Int.ofNat (t / q)) S) false)
      rw [hl, hr]
      exact hstep
    · have hrq : t % q + 1 = q := by omega
      have hdivmod' : t + 1 = q * (t / q + 1) := by
        rw [hdivmod, hrq, Nat.mul_succ]
      have hmod : (t + 1) % q = 0 := by
        rw [hdivmod', Nat.mul_mod_right]
      have hdiv : (t + 1) / q = t / q + 1 := by
        rw [hdivmod', Nat.mul_div_right _ hq]
      show (Nat.repeat (gliderRingStep S) ((t + 1) % q) row0).getD
        (intModNat (i - (p : Int) * Int.ofNat ((t + 1) / q)) S) false = _
      rw [hmod, hdiv]
      let idx' := intModNat (i - (p : Int) * Int.ofNat (t / q + 1)) S
      have hidx' : idx' < S := intModNat_lt _ S hS
      have hgl := hglider idx' hidx'
      have hidx_eq : (idx' + p) % S = idx := by
        show (intModNat (i - (p : Int) * Int.ofNat (t / q + 1)) S + p) % S =
             intModNat (i - (p : Int) * Int.ofNat (t / q)) S
        rw [show i - (p : Int) * Int.ofNat (t / q + 1) =
                 (i - (p : Int) * Int.ofNat (t / q)) - (p : Int) by
          have : Int.ofNat (t / q + 1) = Int.ofNat (t / q) + 1 := rfl
          rw [this, Int.mul_add, Int.mul_one]; omega]
        exact intModNat_sub_p_add_p _ p S hS
      show row0.getD idx' false =
        rule ((Nat.repeat (gliderRingStep S) (t % q) row0).getD
               (intModNat (i - 1 - (p : Int) * Int.ofNat (t / q)) S) false)
             ((Nat.repeat (gliderRingStep S) (t % q) row0).getD idx false)
             ((Nat.repeat (gliderRingStep S) (t % q) row0).getD
               (intModNat (i + 1 - (p : Int) * Int.ofNat (t / q)) S) false)
      rw [hl, hr, ← hgl, hidx_eq]
      rw [hrq] at hstep
      exact hstep
  have hevol : ∀ t i, evol (X 0) t i = X t i := evol_eq_of_step hstepX
  refine ⟨X 0, ?_, ?_, ?_⟩
  · intro t i
    rw [hevol, hevol]
    show (Nat.repeat (gliderRingStep S) (t % q) row0).getD
           (intModNat (i + (S : Int) - (p : Int) * Int.ofNat (t / q)) S) false =
         (Nat.repeat (gliderRingStep S) (t % q) row0).getD
           (intModNat (i - (p : Int) * Int.ofNat (t / q)) S) false
    rw [show i + (S : Int) - (p : Int) * Int.ofNat (t / q) =
             (i - (p : Int) * Int.ofNat (t / q)) + (S : Int) by omega,
        intModNat_add_S _ S]
  · intro t i
    rw [hevol, hevol]
    show (Nat.repeat (gliderRingStep S) ((t + q) % q) row0).getD
           (intModNat (i + (p : Int) - (p : Int) * Int.ofNat ((t + q) / q)) S) false =
         (Nat.repeat (gliderRingStep S) (t % q) row0).getD
           (intModNat (i - (p : Int) * Int.ofNat (t / q)) S) false
    rw [Nat.add_mod_right, Nat.add_div_right _ hq]
    have hsub : i + (p : Int) - (p : Int) * Int.ofNat (t / q + 1) =
                i - (p : Int) * Int.ofNat (t / q) := by
      have : Int.ofNat (t / q + 1) = Int.ofNat (t / q) + 1 := rfl
      rw [this, Int.mul_add, Int.mul_one]; omega
    rw [hsub]
  · intro t
    rw [hevol]
    show (Nat.repeat (gliderRingStep S) (t % q) row0).getD
      (intModNat ((x₀ : Int) + Int.ofNat (p * t / q) - (p : Int) * Int.ofNat (t / q)) S) false =
      true
    have hdiv : p * t / q = p * (t / q) + p * (t % q) / q := by
      have ht : p * t = q * (p * (t / q)) + p * (t % q) := by
        have h1 : t = q * (t / q) + t % q := (Nat.div_add_mod t q).symm
        calc p * t = p * (q * (t / q) + t % q) := by rw [← h1]
          _ = p * (q * (t / q)) + p * (t % q) := Nat.mul_add p _ _
          _ = q * (p * (t / q)) + p * (t % q) := by
              rw [← Nat.mul_assoc, Nat.mul_comm p q, Nat.mul_assoc]
      rw [ht, Nat.mul_add_div hq]
    rw [hdiv]
    have hsub : (x₀ : Int) + Int.ofNat (p * (t / q) + p * (t % q) / q) -
                (p : Int) * Int.ofNat (t / q) =
                Int.ofNat (x₀ + p * (t % q) / q) := by
      change (x₀ : Int) + ((p * (t / q) + p * (t % q) / q : Nat) : Int) -
             (p : Int) * ((t / q : Nat) : Int) =
             ((x₀ + p * (t % q) / q : Nat) : Int)
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul]; omega
    rw [hsub]
    have hmod : intModNat (Int.ofNat (x₀ + p * (t % q) / q)) S = (x₀ + p * (t % q) / q) % S := by
      unfold intModNat
      change (((x₀ + p * (t % q) / q : Nat) : Int) % (S : Int)).toNat = _
      rw [← Int.natCast_emod]; rfl
    rw [hmod]
    exact hray (t % q) (Nat.mod_lt t hq)

private def bitsOfString (s : String) : List Bool :=
  s.toList.map (· == '1')

private theorem slope_one_not_spatially_periodic_aux
    (x : Int → Bool) (S : Nat) (hS : 0 < S) (hper : ∀ i : Int, x (i + (S : Int)) = x i)
    (x₀ : Int) :
    ¬ (∀ t : Nat, evol x t (x₀ + (t : Int)) = true) := by
  intro hray
  have hwhite : evol x 0 (x₀ + (S : Int)) = false := by
    have h := diag_run_white x x₀ 0 (S + 1)
      (fun t _ => by
        show evol x (0 + (t + 1)) (x₀ + ((0 + (t + 1) : Nat) : Int)) =
             evol x (0 + t) (x₀ + ((0 + t : Nat) : Int))
        rw [hray (0 + (t + 1)), hray (0 + t)])
      S 0 (by omega) (by omega)
    simpa [Nat.add_zero, Int.ofNat_zero] using h
  have hblack : evol x 0 (x₀ + (S : Int)) = true := by
    change x (x₀ + (S : Int)) = true
    rw [hper x₀]
    simpa [evol] using hray 0
  rw [hwhite] at hblack
  exact Bool.noConfusion hblack

/-- Spatially periodic black-ray glider rings and slope `+1` non-periodicity: (1) there exist
explicit spatially periodic Rule 30 glider-ring configurations realizing an infinite all-black
staircase ray at all seven non-negative slopes `0/1` (`S = 2`), `1/7` (`S = 58`), `1/4`
(`S = 17`), `1/3` (`S = 14`), `2/5` (`S = 28`), `1/2` (`S = 5`), and `3/5` (`S = 8`); and (2) no
spatially periodic configuration (`S > 0`) admits an infinite all-black slope `+1` ray
`t ↦ evol x t (x₀ + t)`. -/
theorem glider_rings_and_slope_one_non_periodic :
    (∃ x : Int → Bool,
      (∀ t i, evol x t (i + 2) = evol x t i) ∧
      (∀ t i, evol x (t + 1) i = evol x t i) ∧
      (∀ t : Nat, evol x t 1 = true)) ∧
    (∃ x : Int → Bool,
      (∀ t i, evol x t (i + 58) = evol x t i) ∧
      (∀ t i, evol x (t + 7) (i + 1) = evol x t i) ∧
      (∃ x₀ : Nat, ∀ t : Nat, evol x t ((x₀ : Int) + ((t / 7 : Nat) : Int)) = true)) ∧
    (∃ x : Int → Bool,
      (∀ t i, evol x t (i + 17) = evol x t i) ∧
      (∀ t i, evol x (t + 4) (i + 1) = evol x t i) ∧
      (∃ x₀ : Nat, ∀ t : Nat, evol x t ((x₀ : Int) + ((t / 4 : Nat) : Int)) = true)) ∧
    (∃ x : Int → Bool,
      (∀ t i, evol x t (i + 14) = evol x t i) ∧
      (∀ t i, evol x (t + 3) (i + 1) = evol x t i) ∧
      (∃ x₀ : Nat, ∀ t : Nat, evol x t ((x₀ : Int) + ((t / 3 : Nat) : Int)) = true)) ∧
    (∃ x : Int → Bool,
      (∀ t i, evol x t (i + 28) = evol x t i) ∧
      (∀ t i, evol x (t + 5) (i + 2) = evol x t i) ∧
      (∃ x₀ : Nat, ∀ t : Nat, evol x t ((x₀ : Int) + ((2 * t / 5 : Nat) : Int)) = true)) ∧
    (∃ x : Int → Bool,
      (∀ t i, evol x t (i + 5) = evol x t i) ∧
      (∀ t i, evol x (t + 2) (i + 1) = evol x t i) ∧
      (∃ x₀ : Nat, ∀ t : Nat, evol x t ((x₀ : Int) + ((t / 2 : Nat) : Int)) = true)) ∧
    (∃ x : Int → Bool,
      (∀ t i, evol x t (i + 8) = evol x t i) ∧
      (∀ t i, evol x (t + 5) (i + 3) = evol x t i) ∧
      (∃ x₀ : Nat, ∀ t : Nat, evol x t ((x₀ : Int) + ((3 * t / 5 : Nat) : Int)) = true)) ∧
    (∀ (x : Int → Bool) (S : Nat), 0 < S → (∀ i : Int, x (i + (S : Int)) = x i) →
      ∀ x₀ : Int, ¬ (∀ t : Nat, evol x t (x₀ + (t : Int)) = true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, slope_one_not_spatially_periodic_aux⟩
  · simpa using gliderRing_realizes_black_ray 2 0 1 1 (bitsOfString "01") (by decide)
  · obtain ⟨x, h1, h2, h3⟩ :=
      gliderRing_realizes_black_ray 58 1 7 0
        (bitsOfString "1001101010001110100101011000010101111001011011000111101010")
        (by decide +kernel)
    exact ⟨x, h1, h2, 0, by simpa using h3⟩
  · obtain ⟨x, h1, h2, h3⟩ :=
      gliderRing_realizes_black_ray 17 1 4 5
        (bitsOfString "10010111010001101")
        (by decide +kernel)
    exact ⟨x, h1, h2, 5, by simpa using h3⟩
  · obtain ⟨x, h1, h2, h3⟩ :=
      gliderRing_realizes_black_ray 14 1 3 5
        (bitsOfString "11110100110000")
        (by decide +kernel)
    exact ⟨x, h1, h2, 5, by simpa using h3⟩
  · obtain ⟨x, h1, h2, h3⟩ :=
      gliderRing_realizes_black_ray 28 2 5 0
        (bitsOfString "1000110000011111100100110110")
        (by decide +kernel)
    exact ⟨x, h1, h2, 0, by simpa using h3⟩
  · obtain ⟨x, h1, h2, h3⟩ :=
      gliderRing_realizes_black_ray 5 1 2 4
        (bitsOfString "11001")
        (by decide +kernel)
    exact ⟨x, h1, h2, 4, by simpa using h3⟩
  · obtain ⟨x, h1, h2, h3⟩ :=
      gliderRing_realizes_black_ray 8 3 5 7
        (bitsOfString "11000001")
        (by decide +kernel)
    exact ⟨x, h1, h2, 7, by simpa using h3⟩

end Ruliology.CellularAutomata.Rule30ChiralRayRigidity
