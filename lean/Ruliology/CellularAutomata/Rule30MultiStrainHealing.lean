module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Multi-strain error healing vs. logic collapse in Rule 30

- `five_cell_shielded_dag_contraction`, `evol_altZ_shield_and_two_ninths_invasion`: a shielded
  5-cell frontier reaches `(false, true)` within `9` steps under arbitrary adversarial inputs,
  forcing `altZ` to invade infinite multi-strain chaos on `p >= 2*M` at speed `2/9`.
- `zrow_altNat_global_multistrain_healing`: every perturbation of `altNat` bounded by `2*R`
  (`R >= 1`) extinguishes globally across all `k : Nat` by `t = 9 * R - 6`.
- `drvOne_single_vs_multistrain_iff`: under `wall = true` around `onesRow`, finitely-perturbed
  rows heal iff `forall k >= 2, R k = true` (`k = 1` heals in `1` step; `k >= 2` collapses forever).
- `inverseEight_first_heals_second_collapses`: under sideways driver `01111111` (`P = 8`), gate `0`
  heals at all times `t : Nat` from depth `4`, yet gate `1` locks into spatial period `14` from
  depth `46` (`flipping t = 0 at d = 46 + 14*k` and row `8*m` for gate `m + 1`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MultiStrainHealing
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30ZeroBoundary

/-! ### 1. Five-cell shielded DAG contraction and speed-`2/9` crystal invasion on `Int` -/

private theorem rule_eq_xor_or (a b c : Bool) : rule a b c = xor a (b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem evol_zero_step (x : Int -> Bool) (p : Int) : evol x 0 p = x p := rfl
private theorem evol_succ_step (x : Int -> Bool) (n : Nat) (p : Int) :
    evol x (n + 1) p = rule (evol x n (p - 1)) (evol x n p) (evol x n (p + 1)) := rfl

private theorem evol_semiflow : forall (s d : Nat) (x : Int -> Bool) (p : Int),
    evol (fun q => evol x s q) d p = evol x (s + d) p
  | s, 0, x, p => by rw [evol_zero_step, Nat.add_zero]
  | s, d + 1, x, p => by
      rw [evol_succ_step, evol_semiflow s d x (p - 1), evol_semiflow s d x p,
          evol_semiflow s d x (p + 1), Nat.add_succ, ← evol_succ_step]

/-- Spatially alternating stationary crystal `...010101...` on `Int` (`true` on odd integers). -/
def altZ (p : Int) : Bool := p % 2 == 1

private theorem altZ_even (m : Int) : altZ (2 * m) = false := by unfold altZ; simp
private theorem altZ_odd (m : Int) : altZ (2 * m + 1) = true := by unfold altZ; simp
private theorem altZ_odd_sub (m : Int) : altZ (2 * m - 1) = true := by unfold altZ; simp

private theorem evol_altZ_fixed : forall (t : Nat) (p : Int), evol altZ t p = altZ p
  | 0, p => evol_zero_step altZ p
  | t + 1, p => by
      rw [evol_succ_step, evol_altZ_fixed t (p - 1), evol_altZ_fixed t p,
          evol_altZ_fixed t (p + 1), rule_eq_xor_or]
      unfold altZ
      by_cases hp : p % 2 = 1
      · have hm : (p - 1) % 2 = 0 := by omega
        have hpl : (p + 1) % 2 = 0 := by omega
        simp [hp, hm, hpl]
      · have hp0 : p % 2 = 0 := by omega
        have hm : (p - 1) % 2 = 1 := by omega
        have hpl : (p + 1) % 2 = 1 := by omega
        simp [hp0, hm, hpl]

private theorem evol_altZ_left_shield (M : Int) (x : Int -> Bool)
    (hx : forall p : Int, p < 2 * M -> x p = altZ p) :
    forall (t : Nat) (p : Int), p < 2 * M -> evol x t p = altZ p
  | 0, p, hp => by rw [evol_zero_step]; exact hx p hp
  | t + 1, p, hp => by
      rw [evol_succ_step, rule_eq_xor_or]
      by_cases hp1 : p + 1 < 2 * M
      · rw [evol_altZ_left_shield M x hx t (p - 1) (by omega),
            evol_altZ_left_shield M x hx t p hp,
            evol_altZ_left_shield M x hx t (p + 1) hp1, ← rule_eq_xor_or]
        have hf := evol_altZ_fixed 1 p
        rw [evol_succ_step, evol_zero_step, evol_zero_step, evol_zero_step] at hf
        exact hf
      · have hpeq : p = 2 * M - 1 := by omega
        subst hpeq
        rw [evol_altZ_left_shield M x hx t (2 * M - 1 - 1) (by omega),
            evol_altZ_left_shield M x hx t (2 * M - 1) (by omega)]
        have hev : altZ (2 * M - 1 - 1) = false := by
          have hsub : 2 * M - 1 - 1 = 2 * (M - 1) := by omega
          rw [hsub]; exact altZ_even (M - 1)
        rw [hev, altZ_odd_sub M, Bool.true_or]; rfl

/-- Packs five booleans `(b0, b1, b2, b3, b4)` into a 5-bit natural number `< 32`. -/
def pack5 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0)

theorem pack5_lt : forall b0 b1 b2 b3 b4 : Bool, pack5 b0 b1 b2 b3 b4 < 32 := by decide

private theorem pack5_bits : forall b0 b1 b2 b3 b4 : Bool,
    (pack5 b0 b1 b2 b3 b4).testBit 0 = b0 ∧ (pack5 b0 b1 b2 b3 b4).testBit 1 = b1 ∧
    (pack5 b0 b1 b2 b3 b4).testBit 2 = b2 ∧ (pack5 b0 b1 b2 b3 b4).testBit 3 = b3 ∧
    (pack5 b0 b1 b2 b3 b4).testBit 4 = b4 := by decide

/-- One-step Rule 30 transition of a 5-cell frontier shielded by `true` at `-1` and driven by `z` at `+5`. -/
def fiveShieldStep (m : Nat) (z : Bool) : Nat :=
  let b0 := m.testBit 0; let b1 := m.testBit 1; let b2 := m.testBit 2
  let b3 := m.testBit 3; let b4 := m.testBit 4
  pack5 (xor true (b0 || b1)) (xor b0 (b1 || b2)) (xor b1 (b2 || b3))
        (xor b2 (b3 || b4)) (xor b3 (b4 || z))

theorem fiveShieldStep_lt (m : Nat) (z : Bool) : fiveShieldStep m z < 32 := pack5_lt _ _ _ _ _

/-- Checks whether the leading 2-cell pair `(b0, b1)` has reached the crystal state `(false, true)`. -/
def isPairHealed (m : Nat) : Bool := (!m.testBit 0) && m.testBit 1

/-- Iterates `fiveShieldStep` along an arbitrary boundary bit sequence `zs : Nat -> Bool`. -/
def runFive : Nat -> (Nat -> Bool) -> Nat -> Nat
  | 0, _, m => m
  | t + 1, zs, m => runFive t (fun i => zs (i + 1)) (fiveShieldStep m (zs 0))

/-- Exact reachability predicate testing if an adversarial stream can avoid `isPairHealed` for `k` steps. -/
def canAvoid : Nat -> Fin 32 -> Bool
  | 0, m => !isPairHealed m.val
  | k + 1, m =>
      (!isPairHealed m.val) &&
      (canAvoid k ⟨fiveShieldStep m.val false, fiveShieldStep_lt m.val false⟩ ||
       canAvoid k ⟨fiveShieldStep m.val true, fiveShieldStep_lt m.val true⟩)

private theorem canAvoid_nine_false : forall m : Fin 32, canAvoid 9 m = false := by decide

private theorem canAvoid_sound : forall (k : Nat) (m : Fin 32) (zs : Nat -> Bool),
    canAvoid k m = false -> exists s, s ≤ k ∧ isPairHealed (runFive s zs m.val) = true
  | 0, m, _, h => by cases hp : isPairHealed m.val <;> simp_all [canAvoid, runFive]
  | k + 1, m, zs, h => by
      simp only [canAvoid] at h
      cases hp : isPairHealed m.val
      · simp only [hp, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at h
        cases h0 : zs 0
        · obtain ⟨s0, hs0, hok⟩ := canAvoid_sound k ⟨fiveShieldStep m.val false, _⟩ (fun i => zs (i + 1)) h.1
          exact ⟨s0 + 1, Nat.succ_le_succ hs0, by simp only [runFive, h0]; exact hok⟩
        · obtain ⟨s0, hs0, hok⟩ := canAvoid_sound k ⟨fiveShieldStep m.val true, _⟩ (fun i => zs (i + 1)) h.2
          exact ⟨s0 + 1, Nat.succ_le_succ hs0, by simp only [runFive, h0]; exact hok⟩
      · exact ⟨0, Nat.zero_le _, hp⟩

/-- **Five-Cell Shielded DAG Contraction (`five_cell_shielded_dag_contraction`):**
for every initial 5-cell state `(b0, b1, b2, b3, b4)` shielded by `true` on one side and driven by
an **arbitrary** adversarial Boolean sequence `zs : Nat -> Bool` on the other, `runFive` hits
the healed crystal pair `(false, true)` at some step `s <= 9`. -/
theorem five_cell_shielded_dag_contraction (b0 b1 b2 b3 b4 : Bool) (zs : Nat -> Bool) :
    exists s, s ≤ 9 ∧
      (runFive s zs (pack5 b0 b1 b2 b3 b4)).testBit 0 = false ∧
      (runFive s zs (pack5 b0 b1 b2 b3 b4)).testBit 1 = true := by
  let m : Fin 32 := ⟨pack5 b0 b1 b2 b3 b4, pack5_lt b0 b1 b2 b3 b4⟩
  obtain ⟨s, hs, hh⟩ := canAvoid_sound 9 m zs (canAvoid_nine_false m)
  refine ⟨s, hs, ?_, ?_⟩
  · cases h0 : (runFive s zs m.val).testBit 0 <;> simp_all [isPairHealed, m]
  · cases h1 : (runFive s zs m.val).testBit 1 <;> simp_all [isPairHealed, m]

private def packEvol5 (x : Int -> Bool) (M : Int) (t : Nat) : Nat :=
  pack5 (evol x t (2 * M)) (evol x t (2 * M + 1)) (evol x t (2 * M + 2))
        (evol x t (2 * M + 3)) (evol x t (2 * M + 4))

private theorem runFive_eq_packEvol5 (M : Int) (x : Int -> Bool)
    (hx : forall p : Int, p < 2 * M -> x p = altZ p) :
    forall (s t0 : Nat),
      runFive s (fun i => evol x (t0 + i) (2 * M + 5)) (packEvol5 x M t0) = packEvol5 x M (t0 + s)
  | 0, t0 => by simp [runFive]
  | s + 1, t0 => by
      simp only [runFive, Nat.add_zero]
      have hstep : fiveShieldStep (packEvol5 x M t0) (evol x t0 (2 * M + 5)) = packEvol5 x M (t0 + 1) := by
        unfold fiveShieldStep packEvol5
        have hb := pack5_bits (evol x t0 (2 * M)) (evol x t0 (2 * M + 1))
          (evol x t0 (2 * M + 2)) (evol x t0 (2 * M + 3)) (evol x t0 (2 * M + 4))
        rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]
        have hsh : evol x t0 (2 * M - 1) = true :=
          (evol_altZ_left_shield M x hx t0 (2 * M - 1) (by omega)).trans (altZ_odd_sub M)
        have e0 : evol x (t0 + 1) (2 * M) = xor true (evol x t0 (2 * M) || evol x t0 (2 * M + 1)) := by
          rw [evol_succ_step, rule_eq_xor_or, hsh]
        have e1 : evol x (t0 + 1) (2 * M + 1) = xor (evol x t0 (2 * M)) (evol x t0 (2 * M + 1) || evol x t0 (2 * M + 2)) := by
          rw [evol_succ_step, rule_eq_xor_or, show 2 * M + 1 - 1 = 2 * M by omega, show 2 * M + 1 + 1 = 2 * M + 2 by omega]
        have e2 : evol x (t0 + 1) (2 * M + 2) = xor (evol x t0 (2 * M + 1)) (evol x t0 (2 * M + 2) || evol x t0 (2 * M + 3)) := by
          rw [evol_succ_step, rule_eq_xor_or, show 2 * M + 2 - 1 = 2 * M + 1 by omega, show 2 * M + 2 + 1 = 2 * M + 3 by omega]
        have e3 : evol x (t0 + 1) (2 * M + 3) = xor (evol x t0 (2 * M + 2)) (evol x t0 (2 * M + 3) || evol x t0 (2 * M + 4)) := by
          rw [evol_succ_step, rule_eq_xor_or, show 2 * M + 3 - 1 = 2 * M + 2 by omega, show 2 * M + 3 + 1 = 2 * M + 4 by omega]
        have e4 : evol x (t0 + 1) (2 * M + 4) = xor (evol x t0 (2 * M + 3)) (evol x t0 (2 * M + 4) || evol x t0 (2 * M + 5)) := by
          rw [evol_succ_step, rule_eq_xor_or, show 2 * M + 4 - 1 = 2 * M + 3 by omega, show 2 * M + 4 + 1 = 2 * M + 5 by omega]
        rw [e0, e1, e2, e3, e4]
      rw [hstep]
      have hsh_fn : (fun i => evol x (t0 + (i + 1)) (2 * M + 5)) =
          (fun i => evol x (t0 + 1 + i) (2 * M + 5)) := by funext i; congr 1; omega
      rw [hsh_fn, runFive_eq_packEvol5 M x hx s (t0 + 1)]
      exact congrArg (packEvol5 x M) (by omega)

private theorem evol_altZ_advance_one (M : Int) (x : Int -> Bool)
    (hx : forall p : Int, p < 2 * M -> x p = altZ p) :
    forall t : Nat, 9 ≤ t -> forall p : Int, p < 2 * (M + 1) -> evol x t p = altZ p := by
  obtain ⟨s, hs9, hb0, hb1⟩ := five_cell_shielded_dag_contraction
    (evol x 0 (2 * M)) (evol x 0 (2 * M + 1)) (evol x 0 (2 * M + 2))
    (evol x 0 (2 * M + 3)) (evol x 0 (2 * M + 4)) (fun i => evol x (0 + i) (2 * M + 5))
  have hpack := runFive_eq_packEvol5 M x hx s 0
  unfold packEvol5 at hpack; rw [hpack, Nat.zero_add] at hb0 hb1
  have hbits := pack5_bits (evol x s (2 * M)) (evol x s (2 * M + 1))
    (evol x s (2 * M + 2)) (evol x s (2 * M + 3)) (evol x s (2 * M + 4))
  rw [hbits.1] at hb0; rw [hbits.2.1] at hb1
  have hxs : forall p : Int, p < 2 * (M + 1) -> evol x s p = altZ p := by
    intro p hp
    by_cases hpM : p < 2 * M
    · exact evol_altZ_left_shield M x hx s p hpM
    · have hc : p = 2 * M ∨ p = 2 * M + 1 := by omega
      rcases hc with rfl | rfl
      · exact hb0.trans (altZ_even M).symm
      · exact hb1.trans (altZ_odd M).symm
  intro t ht9 p hp
  have ht_eq : t = s + (t - s) := by omega
  rw [ht_eq, ← evol_semiflow s (t - s) x p]
  exact evol_altZ_left_shield (M + 1) (fun q => evol x s q) hxs (t - s) p hp

/-- **Two-Sided Alternating Crystal Shield and Speed-`2/9` Invasion Law (`evol_altZ_shield_and_two_ninths_invasion`):**
1. `altZ` is an exact stationary fixed point of `evol`;
2. If `x : Int -> Bool` agrees with `altZ` on `p < 2*M` (and is **completely arbitrary** on `p >= 2*M`),
   then for every `r : Nat`, every `t >= 9 * r`, and every `p < 2 * M + 2 * r`, `evol x t p = altZ p`. -/
theorem evol_altZ_shield_and_two_ninths_invasion :
    (forall (t : Nat) (p : Int), evol altZ t p = altZ p) ∧
    (forall (M : Int) (x : Int -> Bool), (forall p : Int, p < 2 * M -> x p = altZ p) ->
      forall (r : Nat) (t : Nat), 9 * r ≤ t ->
        forall p : Int, p < 2 * M + 2 * (r : Int) -> evol x t p = altZ p) := by
  refine ⟨evol_altZ_fixed, ?_⟩
  intro M x hx r
  induction r generalizing M x with
  | zero =>
      intro t _ p hp; simp only [Int.ofNat_zero, Int.mul_zero, Int.add_zero] at hp
      exact evol_altZ_left_shield M x hx t p hp
  | succ r ih =>
      intro t ht p hp
      have hx9 := evol_altZ_advance_one M x hx 9 (Nat.le_refl 9)
      have ht_split : t = 9 + (t - 9) := by omega
      rw [ht_split, ← evol_semiflow 9 (t - 9) x p]
      exact ih (M + 1) (fun q => evol x 9 q) hx9 (t - 9) (by omega) p (by omega)

/-! ### 2. Universal `9R - 6` global multi-strain extinction on `Rule30ZeroBoundary.zrow` -/

/-- Stationary alternating crystal `0, 1, 0, 1, ...` on `Nat` (`false` at wall `0`). -/
def altNat (k : Nat) : Bool := k % 2 == 1

private theorem altNat_even (r : Nat) : altNat (2 * r) = false := by unfold altNat; simp
private theorem altNat_odd (r : Nat) : altNat (2 * r + 1) = true := by unfold altNat; simp

private theorem zrow_semiflow : forall (s d : Nat) (L : Nat -> Bool) (k : Nat),
    zrow (zrow L s) d k = zrow L (s + d) k
  | s, 0, L, 0 => by simp [zrow_wall]
  | s, 0, L, k + 1 => by rw [zrow_zero]; rfl
  | s, d + 1, L, 0 => by simp [zrow_wall]
  | s, d + 1, L, k + 1 => by
      have hs : s + (d + 1) = (s + d) + 1 := by omega
      rw [zrow_succ, zrow_semiflow s d L (k + 2), zrow_semiflow s d L (k + 1),
          zrow_semiflow s d L k, hs, zrow_succ]

private theorem zrow_altNat_fixed : forall (t k : Nat), zrow altNat t k = altNat k
  | 0, 0 => by simp [zrow_wall, altNat]
  | 0, k + 1 => by rw [zrow_zero]
  | t + 1, 0 => by simp [zrow_wall, altNat]
  | t + 1, k + 1 => by
      rw [zrow_succ, zrow_altNat_fixed t (k + 2), zrow_altNat_fixed t (k + 1), zrow_altNat_fixed t k]
      unfold altNat
      by_cases hk : k % 2 = 1
      · have h1 : (k + 1) % 2 = 0 := by omega
        have h2 : (k + 2) % 2 = 1 := by omega
        simp [hk, h1, h2]
      · have hk0 : k % 2 = 0 := by omega
        have h1 : (k + 1) % 2 = 1 := by omega
        have h2 : (k + 2) % 2 = 0 := by omega
        simp [hk0, h1, h2]

private theorem zrow_altNat_right_shield (R : Nat) (L : Nat -> Bool)
    (hL : forall k : Nat, 2 * R < k -> L k = altNat k) :
    forall (t k : Nat), 2 * R < k -> zrow L t k = altNat k
  | 0, 0, hk => by omega
  | 0, k + 1, hk => by rw [zrow_zero]; exact hL (k + 1) hk
  | t + 1, 0, hk => by omega
  | t + 1, k + 1, hk => by
      rw [zrow_succ]
      by_cases hk0 : 2 * R < k
      · rw [zrow_altNat_right_shield R L hL t (k + 2) (by omega),
            zrow_altNat_right_shield R L hL t (k + 1) (by omega),
            zrow_altNat_right_shield R L hL t k hk0]
        have hf := zrow_altNat_fixed 1 (k + 1)
        rw [zrow_succ, zrow_altNat_fixed 0 (k + 2), zrow_altNat_fixed 0 (k + 1), zrow_altNat_fixed 0 k] at hf
        exact hf
      · have hkeq : k = 2 * R := by omega
        subst hkeq
        rw [zrow_altNat_right_shield R L hL t (2 * R + 2) (by omega),
            zrow_altNat_right_shield R L hL t (2 * R + 1) (by omega)]
        have h22 : 2 * R + 2 = 2 * (R + 1) := by omega
        rw [h22, altNat_even (R + 1), altNat_odd R, Bool.true_or]; rfl

private def pack4 (b1 b2 b3 b4 : Bool) : Nat :=
  (if b1 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 4 else 0) + (if b4 then 8 else 0)

private theorem pack4_bits : forall b1 b2 b3 b4 : Bool,
    (pack4 b1 b2 b3 b4).testBit 0 = b1 ∧ (pack4 b1 b2 b3 b4).testBit 1 = b2 ∧
    (pack4 b1 b2 b3 b4).testBit 2 = b3 ∧ (pack4 b1 b2 b3 b4).testBit 3 = b4 := by decide

private def zrow4Step (m : Nat) : Nat :=
  let b1 := m.testBit 0; let b2 := m.testBit 1; let b3 := m.testBit 2; let b4 := m.testBit 3
  pack4 (xor b2 b1) (xor b3 (b2 || b1)) (xor b4 (b3 || b2)) (xor true (b4 || b3))

private def iterZrow4 : Nat -> Nat -> Nat
  | 0, m => m
  | t + 1, m => iterZrow4 t (zrow4Step m)

private theorem iterZrow4_R1_three : forall b1 b2 : Bool, iterZrow4 3 (pack4 b1 b2 true false) = 5 := by decide
private theorem iterZrow4_R2_eleven : forall b1 b2 b3 b4 : Bool, iterZrow4 11 (pack4 b1 b2 b3 b4) = 5 := by decide

private theorem iterZrow4_matches (L : Nat -> Bool) (hL : forall k : Nat, 4 < k -> L k = altNat k) :
    forall t : Nat, iterZrow4 t (pack4 (L 1) (L 2) (L 3) (L 4)) =
      pack4 (zrow L t 1) (zrow L t 2) (zrow L t 3) (zrow L t 4) := by
  intro t
  suffices hgen : forall s d : Nat,
      iterZrow4 d (pack4 (zrow L s 1) (zrow L s 2) (zrow L s 3) (zrow L s 4)) =
        pack4 (zrow L (s + d) 1) (zrow L (s + d) 2) (zrow L (s + d) 3) (zrow L (s + d) 4) by
    simpa [zrow_zero] using hgen 0 t
  intro s d; induction d generalizing s with
  | zero => simp [iterZrow4]
  | succ d ih =>
      simp only [iterZrow4]
      have h1 : zrow4Step (pack4 (zrow L s 1) (zrow L s 2) (zrow L s 3) (zrow L s 4)) =
          pack4 (zrow L (s + 1) 1) (zrow L (s + 1) 2) (zrow L (s + 1) 3) (zrow L (s + 1) 4) := by
        unfold zrow4Step
        have hb := pack4_bits (zrow L s 1) (zrow L s 2) (zrow L s 3) (zrow L s 4)
        rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
        have h5 : zrow L s 5 = true := (zrow_altNat_right_shield 2 L hL s 5 (by decide)).trans (altNat_odd 2)
        simp only [zrow_succ, zrow_wall, h5, Bool.or_false]
      have hsd : s + 1 + d = s + (d + 1) := by omega
      rw [h1, ih (s + 1), hsd]

private theorem zrow_heal_R1 (L : Nat -> Bool) (hL : forall k : Nat, 2 < k -> L k = altNat k)
    (t : Nat) (ht : 3 ≤ t) (k : Nat) : zrow L t k = altNat k := by
  have hm := iterZrow4_matches L (fun j hj => hL j (by omega)) 3
  have h3 : L 3 = true := (hL 3 (by decide)).trans (by decide)
  have h4 : L 4 = false := (hL 4 (by decide)).trans (by decide)
  rw [h3, h4, iterZrow4_R1_three (L 1) (L 2)] at hm
  have hb := pack4_bits (zrow L 3 1) (zrow L 3 2) (zrow L 3 3) (zrow L 3 4); rw [← hm] at hb
  have hz3 : forall j : Nat, zrow L 3 j = altNat j := fun j => by
    by_cases hj2 : 2 < j
    · exact zrow_altNat_right_shield 1 L hL 3 j hj2
    · have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hc with rfl | rfl | rfl
      · simp [zrow_wall, altNat]
      · exact hb.1.symm.trans (by decide)
      · exact hb.2.1.symm.trans (by decide)
  have ht_eq : t = 3 + (t - 3) := by omega
  rw [ht_eq, ← zrow_semiflow 3 (t - 3) L k, show zrow L 3 = altNat from funext hz3, zrow_altNat_fixed]

private theorem zrow_heal_R2 (L : Nat -> Bool) (hL : forall k : Nat, 4 < k -> L k = altNat k)
    (t : Nat) (ht : 11 ≤ t) (k : Nat) : zrow L t k = altNat k := by
  have hm := iterZrow4_matches L hL 11
  rw [iterZrow4_R2_eleven (L 1) (L 2) (L 3) (L 4)] at hm
  have hb := pack4_bits (zrow L 11 1) (zrow L 11 2) (zrow L 11 3) (zrow L 11 4); rw [← hm] at hb
  have hz11 : forall j : Nat, zrow L 11 j = altNat j := fun j => by
    by_cases hj4 : 4 < j
    · exact zrow_altNat_right_shield 2 L hL 11 j hj4
    · have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · simp [zrow_wall, altNat]
      · exact hb.1.symm.trans (by decide)
      · exact hb.2.1.symm.trans (by decide)
      · exact hb.2.2.1.symm.trans (by decide)
      · exact hb.2.2.2.symm.trans (by decide)
  have ht_eq : t = 11 + (t - 11) := by omega
  rw [ht_eq, ← zrow_semiflow 11 (t - 11) L k, show zrow L 11 = altNat from funext hz11, zrow_altNat_fixed]

private def packZrow5 (L : Nat -> Bool) (R t : Nat) : Nat :=
  pack5 (zrow L t (2 * R)) (zrow L t (2 * R - 1)) (zrow L t (2 * R - 2))
        (zrow L t (2 * R - 3)) (zrow L t (2 * R - 4))

private theorem runFive_eq_packZrow5 (R : Nat) (hR : 3 ≤ R) (L : Nat -> Bool)
    (hL : forall k : Nat, 2 * R < k -> L k = altNat k) :
    forall (s t0 : Nat),
      runFive s (fun i => zrow L (t0 + i) (2 * R - 5)) (packZrow5 L R t0) = packZrow5 L R (t0 + s)
  | 0, t0 => by simp [runFive]
  | s + 1, t0 => by
      simp only [runFive, Nat.add_zero]
      have hstep : fiveShieldStep (packZrow5 L R t0) (zrow L t0 (2 * R - 5)) = packZrow5 L R (t0 + 1) := by
        unfold fiveShieldStep packZrow5
        have hb := pack5_bits (zrow L t0 (2 * R)) (zrow L t0 (2 * R - 1))
          (zrow L t0 (2 * R - 2)) (zrow L t0 (2 * R - 3)) (zrow L t0 (2 * R - 4))
        rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]
        have hsh : zrow L t0 (2 * R + 1) = true :=
          (zrow_altNat_right_shield R L hL t0 (2 * R + 1) (by omega)).trans (altNat_odd R)
        have zstep : forall c : Nat, 1 ≤ c ->
            zrow L (t0 + 1) c = xor (zrow L t0 (c + 1)) (zrow L t0 c || zrow L t0 (c - 1)) := by
          intro c hc; obtain ⟨d, rfl⟩ : exists d, c = d + 1 := ⟨c - 1, by omega⟩; simp [zrow_succ]
        rw [zstep (2 * R) (by omega), hsh, zstep (2 * R - 1) (by omega),
            zstep (2 * R - 2) (by omega), zstep (2 * R - 3) (by omega), zstep (2 * R - 4) (by omega)]
        have c1 : 2 * R - 1 + 1 = 2 * R := by omega
        have c2 : 2 * R - 1 - 1 = 2 * R - 2 := by omega
        have c3 : 2 * R - 2 + 1 = 2 * R - 1 := by omega
        have c4 : 2 * R - 2 - 1 = 2 * R - 3 := by omega
        have c5 : 2 * R - 3 + 1 = 2 * R - 2 := by omega
        have c6 : 2 * R - 3 - 1 = 2 * R - 4 := by omega
        have c7 : 2 * R - 4 + 1 = 2 * R - 3 := by omega
        have c8 : 2 * R - 4 - 1 = 2 * R - 5 := by omega
        rw [c1, c2, c3, c4, c5, c6, c7, c8]
      rw [hstep]
      have hsh_fn : (fun i => zrow L (t0 + (i + 1)) (2 * R - 5)) =
          (fun i => zrow L (t0 + 1 + i) (2 * R - 5)) := by
        funext i; exact congrArg (fun n => zrow L n (2 * R - 5)) (by omega)
      rw [hsh_fn, runFive_eq_packZrow5 R hR L hL s (t0 + 1)]
      exact congrArg (packZrow5 L R) (by omega)

private theorem zrow_altNat_shrink_R (R : Nat) (hR : 3 ≤ R) (L : Nat -> Bool)
    (hL : forall k : Nat, 2 * R < k -> L k = altNat k) :
    forall k : Nat, 2 * (R - 1) < k -> zrow L 9 k = altNat k := by
  obtain ⟨s, hs9, hb0, hb1⟩ := five_cell_shielded_dag_contraction
    (zrow L 0 (2 * R)) (zrow L 0 (2 * R - 1)) (zrow L 0 (2 * R - 2))
    (zrow L 0 (2 * R - 3)) (zrow L 0 (2 * R - 4)) (fun i => zrow L (0 + i) (2 * R - 5))
  have hpack := runFive_eq_packZrow5 R hR L hL s 0
  unfold packZrow5 at hpack; rw [hpack, Nat.zero_add] at hb0 hb1
  have hbits := pack5_bits (zrow L s (2 * R)) (zrow L s (2 * R - 1))
    (zrow L s (2 * R - 2)) (zrow L s (2 * R - 3)) (zrow L s (2 * R - 4))
  rw [hbits.1] at hb0; rw [hbits.2.1] at hb1
  have hzs : forall k : Nat, 2 * (R - 1) < k -> zrow L s k = altNat k := fun k hk => by
    by_cases hkR : 2 * R < k
    · exact zrow_altNat_right_shield R L hL s k hkR
    · have hc : k = 2 * R ∨ k = 2 * R - 1 := by omega
      rcases hc with rfl | rfl
      · exact hb0.trans (altNat_even R).symm
      · have hodd : altNat (2 * R - 1) = true := by
          have he : 2 * R - 1 = 2 * (R - 1) + 1 := by omega
          rw [he]; exact altNat_odd (R - 1)
        exact hb1.trans hodd.symm
  intro k hk
  have h9 : (9 : Nat) = s + (9 - s) := by omega
  rw [h9, ← zrow_semiflow s (9 - s) L k]
  exact zrow_altNat_right_shield (R - 1) (zrow L s) hzs (9 - s) k hk

/-- **Universal Global Multi-Strain Extinction on `zrow` (`zrow_altNat_global_multistrain_healing`):**
1. `altNat` is stationary under `zrow` and every even boundary `2*R` is an impermeable one-way shield;
2. Every multi-strain perturbation `L` agreeing with `altNat` above `2*R` (`R >= 1`) **extinguishes
   globally across all `k : Nat`** in at most `9 * R - 6` steps (and `L = fun k => decide (k = 1 || k = 2 || altNat k ∧ 2 < k)`
   at `R = 1` requires all `3` steps). -/
theorem zrow_altNat_global_multistrain_healing :
    (forall (R : Nat) (L : Nat -> Bool), (forall k : Nat, 2 * R < k -> L k = altNat k) ->
      forall (t k : Nat), 2 * R < k -> zrow L t k = altNat k) ∧
    (forall (R : Nat), 1 ≤ R -> forall L : Nat -> Bool, (forall k : Nat, 2 * R < k -> L k = altNat k) ->
      forall (t : Nat), 9 * R - 6 ≤ t -> forall k : Nat, zrow L t k = altNat k) := by
  refine ⟨zrow_altNat_right_shield, ?_⟩
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
      intro hR1 L hL t ht k
      by_cases hR3 : 3 ≤ R
      · have hz9 := zrow_altNat_shrink_R R hR3 L hL
        have ht_eq : t = 9 + (t - 9) := by omega
        rw [ht_eq, ← zrow_semiflow 9 (t - 9) L k]
        exact ih (R - 1) (by omega) (by omega) (zrow L 9) hz9 (t - 9) (by omega) k
      · have hc : R = 1 ∨ R = 2 := by omega
        rcases hc with rfl | rfl
        · exact zrow_heal_R1 L hL t (by omega) k
        · exact zrow_heal_R2 L hL t (by omega) k

/-! ### 3. Exact `1`-cell healing vs. `>= 2`-strain collapse dichotomy under `wall = true` -/

/-- Half-line Rule 30 evolution driven by constant black boundary wall `true` at column `0`. -/
def drvOne (R : Nat -> Bool) : Nat -> Nat -> Bool
  | 0, 0 => true
  | 0, k + 1 => R (k + 1)
  | _ + 1, 0 => true
  | t + 1, k + 1 => xor (drvOne R t (k + 2)) (drvOne R t (k + 1) || drvOne R t k)

private theorem drvOne_step (R : Nat -> Bool) (t k : Nat) :
    drvOne R (t + 1) (k + 1) = xor (drvOne R t (k + 2)) (drvOne R t (k + 1) || drvOne R t k) := rfl

/-- All-ones reference interior row on `Nat`. -/
def onesRow (_ : Nat) : Bool := true

private theorem drvOne_onesRow_step1 (k : Nat) (hk : 1 ≤ k) : drvOne onesRow 1 k = false := by
  obtain ⟨j, rfl⟩ : exists j, k = j + 1 := ⟨k - 1, by omega⟩
  cases j <;> simp [drvOne, onesRow]

private theorem drvOne_onesRow_front : forall (s k : Nat), s + 1 ≤ k -> drvOne onesRow (s + 1) k = false
  | 0, k, hk => drvOne_onesRow_step1 k hk
  | s + 1, k, hk => by
      obtain ⟨j, rfl⟩ : exists j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [drvOne_step, drvOne_onesRow_front s (j + 2) (by omega),
          drvOne_onesRow_front s (j + 1) (by omega), drvOne_onesRow_front s j (by omega)]
      rfl

private theorem exists_last_false : forall (B : Nat) (R : Nat -> Bool),
    (forall k : Nat, B < k -> R k = true) -> (exists k : Nat, 2 ≤ k ∧ R k = false) ->
    exists M : Nat, 2 ≤ M ∧ R M = false ∧ (forall k : Nat, M < k -> R k = true)
  | 0, R, hB, ⟨k, hk2, hkf⟩ => by rw [hB k (by omega)] at hkf; exact Bool.noConfusion hkf
  | B + 1, R, hB, hex => by
      by_cases hRB : R (B + 1) = false
      · by_cases hge2 : 2 ≤ B + 1
        · exact ⟨B + 1, hge2, hRB, hB⟩
        · obtain ⟨k, hk2, hkf⟩ := hex; rw [hB k (by omega)] at hkf; exact Bool.noConfusion hkf
      · have hRBt : R (B + 1) = true := by cases h : R (B + 1) <;> simp_all
        refine exists_last_false B R (fun k hk => ?_) hex
        by_cases hkeq : k = B + 1
        · subst hkeq; exact hRBt
        · exact hB k (by omega)

private theorem drvOne_top_true_adv (R : Nat -> Bool) :
    forall (s M1 : Nat), 1 ≤ M1 ->
      drvOne R 1 M1 = true -> (forall k : Nat, M1 < k -> drvOne R 1 k = false) ->
      drvOne R (s + 1) (M1 + s) = true ∧ (forall k : Nat, M1 + s < k -> drvOne R (s + 1) k = false)
  | 0, M1, _, hm1, hhi => ⟨hm1, hhi⟩
  | s + 1, M1, hM1, hm1, hhi => by
      obtain ⟨htop, hzero⟩ := drvOne_top_true_adv R s M1 hM1 hm1 hhi
      refine ⟨?_, fun k hk => ?_⟩
      · have heq : M1 + (s + 1) = (M1 + s) + 1 := by omega
        rw [heq, drvOne_step, hzero (M1 + s + 2) (by omega), hzero (M1 + s + 1) (by omega), htop]; rfl
      · obtain ⟨j, rfl⟩ : exists j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [drvOne_step, hzero (j + 2) (by omega), hzero (j + 1) (by omega), hzero j (by omega)]; rfl

/-- **Exact `1`-Cell Healing vs. Multi-Strain Collapse Dichotomy on `drvOne` (`drvOne_single_vs_multistrain_iff`):**
for every finitely-perturbed row `R : Nat -> Bool` (`exists B, forall k > B, R k = true`),
`drvOne R` heals to `drvOne onesRow` at some `T >= 1` **if and only if** `forall k >= 2, R k = true`
(flipping cell `1` heals identically in `1` step, whereas any `false` strain at `k >= 2` separates
`drvOne R t` from `drvOne onesRow t` at **every** `t >= 1`). -/
theorem drvOne_single_vs_multistrain_iff (R : Nat -> Bool) (B : Nat)
    (hfin : forall k : Nat, B < k -> R k = true) :
    ((forall k : Nat, 2 ≤ k -> R k = true) -> forall (t : Nat), 1 ≤ t -> forall k : Nat, drvOne R t k = drvOne onesRow t k) ∧
    ((exists T : Nat, 1 ≤ T ∧ forall k : Nat, drvOne R T k = drvOne onesRow T k) ↔
     (forall k : Nat, 2 ≤ k -> R k = true)) := by
  have h_heal1 : (forall k : Nat, 2 ≤ k -> R k = true) -> forall k : Nat, drvOne R 1 k = drvOne onesRow 1 k := by
    intro hall k
    rcases k with _ | j
    · rfl
    · rw [drvOne_onesRow_step1 (j + 1) (by omega)]
      rcases j with _ | m
      · simp only [drvOne]; rw [hall 2 (by decide), Bool.or_true]; rfl
      · simp only [drvOne]; rw [hall (m + 3) (by omega), hall (m + 2) (by omega), Bool.true_or]; rfl
  have h_prop : forall t : Nat, (forall k : Nat, drvOne R 1 k = drvOne onesRow 1 k) ->
      forall k : Nat, drvOne R (t + 1) k = drvOne onesRow (t + 1) k := by
    intro t h1; induction t with
    | zero => exact h1
    | succ t ih =>
        intro k; rcases k with _ | j
        · rfl
        · rw [drvOne_step R (t + 1) j, drvOne_step onesRow (t + 1) j, ih (j + 2), ih (j + 1), ih j]
  have h_fwd : (forall k : Nat, 2 ≤ k -> R k = true) -> forall t : Nat, 1 ≤ t -> forall k : Nat,
      drvOne R t k = drvOne onesRow t k := by
    intro hall t ht k; obtain ⟨d, rfl⟩ : exists d, t = d + 1 := ⟨t - 1, by omega⟩
    exact h_prop d (h_heal1 hall) k
  refine ⟨h_fwd, ⟨?_, fun hall => ⟨1, Nat.le_refl 1, h_fwd hall 1 (Nat.le_refl 1)⟩⟩⟩
  rintro ⟨T, hT1, heqT⟩ k hk2
  refine Classical.byContradiction fun hnot => ?_
  have hRk : R k = false := by cases h : R k <;> simp_all
  obtain ⟨M, hM2, hRM, hMhi⟩ := exists_last_false B R hfin ⟨k, hk2, hRk⟩
  have hzero_above_M : forall j : Nat, M < j -> drvOne R 1 j = false := by
    intro j hj; obtain ⟨d, rfl⟩ : exists d, j = d + 1 := ⟨j - 1, by omega⟩
    simp only [drvOne]; rw [hMhi (d + 2) (by omega), hMhi (d + 1) hj, Bool.true_or]; rfl
  have hex_M1 : exists M1 : Nat, 1 ≤ M1 ∧ drvOne R 1 M1 = true ∧ (forall j : Nat, M1 < j -> drvOne R 1 j = false) := by
    obtain ⟨m0, rfl⟩ : exists m0, M = m0 + 2 := ⟨M - 2, by omega⟩
    cases hm1 : R (m0 + 1)
    · refine ⟨m0 + 2, by omega, ?_, hzero_above_M⟩
      simp only [drvOne]; rw [hMhi (m0 + 3) (by omega), hRM, Bool.false_or]
      cases m0 <;> simp [hm1]
    · refine ⟨m0 + 1, by omega, ?_, fun j hj => ?_⟩
      · cases m0 <;> simp [drvOne, hRM, hm1]
      · by_cases hjM : m0 + 2 < j
        · exact hzero_above_M j hjM
        · have hjeq : j = m0 + 2 := by omega
          subst hjeq; simp only [drvOne]; rw [hMhi (m0 + 3) (by omega), hRM, Bool.false_or]
          cases m0 <;> simp [hm1]
  obtain ⟨M1, hM1_pos, hM1_t, hM1_z⟩ := hex_M1
  obtain ⟨s, rfl⟩ : exists s, T = s + 1 := ⟨T - 1, by omega⟩
  have hR_true := (drvOne_top_true_adv R s M1 hM1_pos hM1_t hM1_z).1
  have hO_false := drvOne_onesRow_front s (M1 + s) (by omega)
  have hc := heqT (M1 + s); rw [hR_true, hO_false] at hc; exact Bool.noConfusion hc

/-! ### 4. Sideways `P = 8` (`01111111`) first-strain healing vs. second-strain period-`14` collapse -/

/-- Period-`8` sideways driver `01111111` (`false` on multiples of `8`). -/
def driverEight (t : Nat) : Bool := t % 8 != 0

/-- Immediate leftward neighbor column under `driverEight` and free gate stream `u`. -/
def neighborEight (u : Nat -> Bool) (t : Nat) : Bool :=
  xor (xor (driverEight (t + 1)) (driverEight t)) (if t % 8 = 0 then u (t / 8) else false)

/-- Leftward sideways Rule 30 inverse columns under `driverEight`. -/
def inverseEight (u : Nat -> Bool) : Nat -> Nat -> Bool
  | 0 => driverEight
  | 1 => neighborEight u
  | d + 2 => fun t => xor (inverseEight u (d + 1) (t + 1)) (inverseEight u (d + 1) t || inverseEight u d t)

/-- Flips gate `g` of free stream `u`. -/
def flipGate (g : Nat) (u : Nat -> Bool) (j : Nat) : Bool := if j = g then !u j else u j

/-- Silent all-false gate stream and single-gate impulse `oneGate g`. -/
def zeroGates (_ : Nat) : Bool := false
def oneGate (g : Nat) : Nat -> Bool := flipGate g zeroGates

private theorem inverseEight_shift (u : Nat -> Bool) : forall (d t : Nat),
    inverseEight (fun j => u (j + 1)) d t = inverseEight u d (t + 8)
  | 0, t => by
      simp only [inverseEight, driverEight]
      have h : (t + 8) % 8 = t % 8 := by omega
      rw [h]
  | 1, t => by
      simp only [inverseEight, neighborEight, driverEight]
      have h0 : (t + 8) % 8 = t % 8 := by omega
      have h1 : (t + 1 + 8) % 8 = (t + 1) % 8 := by omega
      have h2 : t + 8 + 1 = t + 1 + 8 := by omega
      have hd : (t + 8) / 8 = t / 8 + 1 := by omega
      rw [h2, h1, h0, hd]
  | d + 2, t => by
      simp only [inverseEight]
      have h2 : t + 8 + 1 = t + 1 + 8 := by omega
      rw [inverseEight_shift u (d + 1) (t + 1), inverseEight_shift u (d + 1) t,
          inverseEight_shift u d t, h2]

private theorem inverseEight_agree_above : forall (u v : Nat -> Bool) (T0 : Nat),
    (forall t : Nat, T0 ≤ t -> (t % 8 = 0 -> u (t / 8) = v (t / 8))) ->
    forall (d t : Nat), T0 ≤ t -> inverseEight u d t = inverseEight v d t
  | _, _, _, _, 0, _, _ => rfl
  | u, v, T0, huv, 1, t, ht => by
      simp only [inverseEight, neighborEight]
      by_cases hm : t % 8 = 0
      · simp [hm, huv t ht hm]
      · simp [hm]
  | u, v, T0, huv, d + 2, t, ht => by
      simp only [inverseEight]
      rw [inverseEight_agree_above u v T0 huv (d + 1) (t + 1) (by omega),
          inverseEight_agree_above u v T0 huv (d + 1) t ht,
          inverseEight_agree_above u v T0 huv d t ht]

private theorem inverseEight_flip0_heals_all_time (u : Nat -> Bool) :
    forall (d : Nat), 4 ≤ d -> forall (t : Nat), inverseEight (flipGate 0 u) d t = inverseEight u d t := by
  have h_ge1 : forall (d t : Nat), 1 ≤ t -> inverseEight (flipGate 0 u) d t = inverseEight u d t :=
    inverseEight_agree_above (flipGate 0 u) u 1 (fun t ht _ => by
      have hdiv : t / 8 ≠ 0 := by intro h0; omega
      simp [flipGate, hdiv])
  have hd4_0 : inverseEight (flipGate 0 u) 4 0 = inverseEight u 4 0 := by
    simp only [inverseEight, neighborEight, driverEight, flipGate]; cases u 0 <;> decide
  have hd5_0 : inverseEight (flipGate 0 u) 5 0 = inverseEight u 5 0 := by
    simp only [inverseEight, neighborEight, driverEight, flipGate]; cases u 0 <;> decide
  have hd4 : forall t : Nat, inverseEight (flipGate 0 u) 4 t = inverseEight u 4 t := fun t => by
    rcases t with _ | s; exact hd4_0; exact h_ge1 4 (s + 1) (by omega)
  have hd5 : forall t : Nat, inverseEight (flipGate 0 u) 5 t = inverseEight u 5 t := fun t => by
    rcases t with _ | s; exact hd5_0; exact h_ge1 5 (s + 1) (by omega)
  suffices hpair : forall k : Nat,
      (forall t : Nat, inverseEight (flipGate 0 u) (4 + k) t = inverseEight u (4 + k) t) ∧
      (forall t : Nat, inverseEight (flipGate 0 u) (5 + k) t = inverseEight u (5 + k) t) by
    intro d hd t
    have he : 4 + (d - 4) = d := by omega
    have hp := (hpair (d - 4)).1 t
    rw [he] at hp; exact hp
  intro k; induction k with
  | zero => exact ⟨hd4, hd5⟩
  | succ k ih =>
      refine ⟨fun t => ?_, fun t => ?_⟩
      · have e0 : 4 + (k + 1) = 5 + k := by omega
        rw [e0]; exact ih.2 t
      · have e1 : 5 + (k + 1) = (4 + k) + 2 := by omega
        have e2 : 4 + k + 1 = 5 + k := by omega
        rw [e1]; simp only [inverseEight, e2, ih.2 (t + 1), ih.2 t, ih.1 t]

private def packCol : Nat -> (Nat -> Bool) -> Nat
  | 0, _ => 0
  | n + 1, f => 2 * packCol n (fun t => f (t + 1)) + (if f 0 then 1 else 0)

private theorem packCol_bits : forall (n : Nat) (f : Nat -> Bool) (t : Nat), t < n ->
    (packCol n f).testBit t = f t
  | 0, _, _, ht => by omega
  | n + 1, f, 0, _ => by cases h : f 0 <;> simp [packCol, h, Nat.testBit_zero]
  | n + 1, f, t + 1, ht => by
      rw [Nat.testBit_succ]
      have hd : packCol (n + 1) f / 2 = packCol n (fun s => f (s + 1)) := by
        cases h : f 0 <;> simp [packCol, h] <;> omega
      rw [hd]; exact packCol_bits n (fun s => f (s + 1)) t (by omega)

private def packedInv (a b : Nat) : Nat -> Nat
  | 0 => a
  | n + 1 => packedInv b ((b / 2) ^^^ (b ||| a)) n

private theorem packedInv_matches (u : Nat -> Bool) :
    forall (i a b k t j : Nat), t + i < k ->
      (forall s : Nat, s < k -> a.testBit s = inverseEight u j s) ->
      (forall s : Nat, s < k -> b.testBit s = inverseEight u (j + 1) s) ->
      (packedInv a b i).testBit t = inverseEight u (j + i) t
  | 0, a, _, k, t, _, ht, ha, _ => ha t ht
  | i + 1, a, b, k, t, j, ht, ha, hb => by
      simp only [packedInv]
      have hc : forall s : Nat, s < k - 1 ->
          ((b / 2) ^^^ (b ||| a)).testBit s = inverseEight u (j + 2) s := by
        intro s hs
        rw [Nat.testBit_xor, Nat.testBit_or, ← Nat.testBit_succ,
            hb (s + 1) (by omega), hb s (by omega), ha s (by omega)]
        rfl
      have eq_idx : j + 1 + i = j + (i + 1) := by omega
      rw [← eq_idx]
      exact packedInv_matches u i b ((b / 2) ^^^ (b ||| a)) (k - 1) t (j + 1) (by omega)
        (fun s hs => hb s (by omega)) hc

private def evalEightBit (u : Nat -> Bool) (d t : Nat) : Bool :=
  (packedInv (packCol 72 driverEight) (packCol 72 (neighborEight u)) d).testBit t

private theorem evalEightBit_eq (u : Nat -> Bool) (d t : Nat) (hdt : t + d < 72) :
    evalEightBit u d t = inverseEight u d t := by
  unfold evalEightBit
  have h := packedInv_matches u d (packCol 72 driverEight) (packCol 72 (neighborEight u)) 72 t 0 hdt
    (fun s hs => packCol_bits 72 driverEight s hs)
    (fun s hs => packCol_bits 72 (neighborEight u) s hs)
  simpa using h

private theorem p8_slice_cert :
    (List.range 8).all (fun t => evalEightBit zeroGates 46 t == evalEightBit zeroGates 60 t) = true ∧
    (List.range 8).all (fun t => evalEightBit zeroGates 47 t == evalEightBit zeroGates 61 t) = true ∧
    (List.range 8).all (fun t => evalEightBit (oneGate 1) 46 t == evalEightBit (oneGate 1) 60 t) = true ∧
    (List.range 8).all (fun t => evalEightBit (oneGate 1) 47 t == evalEightBit (oneGate 1) 61 t) = true ∧
    evalEightBit (oneGate 1) 46 0 = true ∧ evalEightBit zeroGates 46 0 = false := by decide +kernel

private theorem zeroGates_time_period (d t : Nat) :
    inverseEight zeroGates d (t + 8) = inverseEight zeroGates d t := by
  have hsh : (fun j => zeroGates (j + 1)) = zeroGates := rfl
  rw [← inverseEight_shift zeroGates d t, hsh]

/-- **Sideways `P = 8` (`01111111`) First-Strain Healing vs. Higher-Strain Period-`14` Collapse (`inverseEight_first_heals_second_collapses`):**
1. Flipping gate `0` (`flipGate 0 u`) heals across **every** stream `u`, **every** `d >= 4`, and **every** `t : Nat`;
2. Flipping gate `1` (`oneGate 1`) heals on `t >= 8` from depth `4` onward, **yet** locks into spatial
   period `14` from depth `46` and flips row `t = 0` at `d = 46 + 14 * k` for **all** `k : Nat`;
3. More generally, for every gate `m + 1` (`m : Nat`) and `k : Nat`, `oneGate (m + 1)` flips row `8 * m` at `d = 46 + 14 * k`. -/
theorem inverseEight_first_heals_second_collapses :
    (forall (u : Nat -> Bool) (d : Nat), 4 ≤ d -> forall t : Nat,
      inverseEight (flipGate 0 u) d t = inverseEight u d t) ∧
    (forall (d : Nat), 4 ≤ d -> forall t : Nat, 8 ≤ t ->
      inverseEight (oneGate 1) d t = inverseEight zeroGates d t) ∧
    (forall k : Nat, inverseEight (oneGate 1) (46 + 14 * k) 0 ≠ inverseEight zeroGates (46 + 14 * k) 0) ∧
    (forall (m k : Nat), inverseEight (oneGate (m + 1)) (46 + 14 * k) (8 * m) ≠
      inverseEight zeroGates (46 + 14 * k) (8 * m)) := by
  have h_ge8 : forall (d : Nat), 4 ≤ d -> forall t : Nat, 8 ≤ t ->
      inverseEight (oneGate 1) d t = inverseEight zeroGates d t := by
    intro d hd t ht
    have ht_sp : t = (t - 8) + 8 := by omega
    rw [ht_sp, ← inverseEight_shift (oneGate 1) d (t - 8), ← inverseEight_shift zeroGates d (t - 8)]
    have hsh1 : (fun j => oneGate 1 (j + 1)) = flipGate 0 zeroGates := by
      funext j; unfold oneGate flipGate zeroGates; by_cases hj : j = 0 <;> simp [hj] <;> omega
    have hsh0 : (fun j => zeroGates (j + 1)) = zeroGates := rfl
    rw [hsh1, hsh0]; exact inverseEight_flip0_heals_all_time zeroGates d hd (t - 8)
  have hc := p8_slice_cert
  have z_low : forall t : Nat, t < 8 ->
      inverseEight zeroGates 46 t = inverseEight zeroGates 60 t ∧
      inverseEight zeroGates 47 t = inverseEight zeroGates 61 t := by
    intro t ht
    have a1 := List.all_eq_true.mp hc.1 t (List.mem_range.mpr ht)
    have a2 := List.all_eq_true.mp hc.2.1 t (List.mem_range.mpr ht)
    simp only [beq_iff_eq] at a1 a2
    rw [evalEightBit_eq _ _ _ (by omega), evalEightBit_eq _ _ _ (by omega)] at a1 a2
    exact ⟨a1, a2⟩
  have z_all : forall t : Nat,
      inverseEight zeroGates 46 t = inverseEight zeroGates 60 t ∧
      inverseEight zeroGates 47 t = inverseEight zeroGates 61 t := by
    intro t; induction t using Nat.strongRecOn with
    | ind t ih =>
        by_cases ht8 : t < 8
        · exact z_low t ht8
        · have hsp : t = (t - 8) + 8 := by omega
          obtain ⟨i1, i2⟩ := ih (t - 8) (by omega)
          rw [hsp, zeroGates_time_period 46, zeroGates_time_period 60,
              zeroGates_time_period 47, zeroGates_time_period 61]
          exact ⟨i1, i2⟩
  have p_all : forall t : Nat,
      inverseEight (oneGate 1) 46 t = inverseEight (oneGate 1) 60 t ∧
      inverseEight (oneGate 1) 47 t = inverseEight (oneGate 1) 61 t := by
    intro t; by_cases ht8 : t < 8
    · have b1 := List.all_eq_true.mp hc.2.2.1 t (List.mem_range.mpr ht8)
      have b2 := List.all_eq_true.mp hc.2.2.2.1 t (List.mem_range.mpr ht8)
      simp only [beq_iff_eq] at b1 b2
      rw [evalEightBit_eq _ _ _ (by omega), evalEightBit_eq _ _ _ (by omega)] at b1 b2
      exact ⟨b1, b2⟩
    · have hge : 8 ≤ t := by omega
      rw [h_ge8 46 (by decide) t hge, h_ge8 60 (by decide) t hge,
          h_ge8 47 (by decide) t hge, h_ge8 61 (by decide) t hge]
      exact z_all t
  have per_prop : forall (u : Nat -> Bool),
      (forall t : Nat, inverseEight u 46 t = inverseEight u 60 t ∧ inverseEight u 47 t = inverseEight u 61 t) ->
      forall n : Nat, (forall t : Nat, inverseEight u (46 + n) t = inverseEight u (60 + n) t) ∧
                      (forall t : Nat, inverseEight u (47 + n) t = inverseEight u (61 + n) t) := by
    intro u hbase n; induction n with
    | zero => exact ⟨fun t => (hbase t).1, fun t => (hbase t).2⟩
    | succ n ih =>
        refine ⟨fun t => ?_, fun t => ?_⟩
        · have e0a : 46 + (n + 1) = 47 + n := by omega
          have e0b : 60 + (n + 1) = 61 + n := by omega
          rw [e0a, e0b]; exact ih.2 t
        · have e1 : 47 + (n + 1) = (46 + n) + 2 := by omega
          have e2 : 61 + (n + 1) = (60 + n) + 2 := by omega
          have e3 : 46 + n + 1 = 47 + n := by omega
          have e4 : 60 + n + 1 = 61 + n := by omega
          rw [e1, e2]; simp only [inverseEight, e3, e4, ih.2 (t + 1), ih.2 t, ih.1 t]
  have col_k : forall k : Nat, inverseEight (oneGate 1) (46 + 14 * k) 0 ≠ inverseEight zeroGates (46 + 14 * k) 0 := by
    have hp_val : inverseEight (oneGate 1) 46 0 = true := by
      rw [← evalEightBit_eq (oneGate 1) 46 0 (by decide)]; exact hc.2.2.2.2.1
    have hz_val : inverseEight zeroGates 46 0 = false := by
      rw [← evalEightBit_eq zeroGates 46 0 (by decide)]; exact hc.2.2.2.2.2
    intro k; induction k with
    | zero => simp [hp_val, hz_val]
    | succ k ih =>
        have eq60 : 46 + 14 * (k + 1) = 60 + 14 * k := by omega
        rw [eq60, ← (per_prop (oneGate 1) p_all (14 * k)).1 0, ← (per_prop zeroGates z_all (14 * k)).1 0]
        exact ih
  refine ⟨inverseEight_flip0_heals_all_time, h_ge8, col_k, fun m k => ?_⟩
  have shift_iter : forall (u : Nat -> Bool) (d s : Nat),
      inverseEight u d (8 * s) = inverseEight (fun j => u (j + s)) d 0 := by
    intro u d s; induction s generalizing u with
    | zero => simp
    | succ s ih =>
        have hm : 8 * (s + 1) = 8 * s + 8 := by omega
        rw [hm, ← inverseEight_shift u d (8 * s), ih (fun j => u (j + 1))]
        exact congrArg (fun f => inverseEight f d 0) (funext fun j => congrArg u (by omega))
  rw [shift_iter (oneGate (m + 1)) _ m, shift_iter zeroGates _ m]
  have hg1 : (fun j => oneGate (m + 1) (j + m)) = oneGate 1 := by
    funext j
    unfold oneGate flipGate zeroGates
    by_cases hj : j = 1
    · subst hj
      have hm : 1 + m = m + 1 := by omega
      simp [hm]
    · have hne : j + m ≠ m + 1 := by omega
      simp [hj, hne]
  have hg0 : (fun j => zeroGates (j + m)) = zeroGates := rfl
  rw [hg1, hg0]; exact col_k k

end Ruliology.CellularAutomata.Rule30MultiStrainHealing
