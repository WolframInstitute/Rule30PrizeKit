module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30LeftReset
public import Ruliology.CellularAutomata.Rule30PeriodDivisibility
public import Ruliology.CellularAutomata.Rule30RankCert

/-!
Author: Jamie McGhee

# BackwardWalk: General-period `P` backward map, seed-edge necessity, and repeat/unique-hit certificates

Generalises `Gap8Cert.bwd` and `SeedEdge` from period 16 to any period `P ≥ 1` (in particular `P = 4` and `P = 8`)
using pure `Nat` bitwise operations, kernel-checked with `decide +kernel` and standard axioms only.
-/

@[expose] public section

set_option autoImplicit false


namespace Ruliology.CellularAutomata
namespace Rule30BackwardWalk
open Rule30PeriodDivisibility Rule30RankCert

open Ruliology.CellularAutomata.Rule30Diagonals
open Ruliology.CellularAutomata.Rule30LeftReset

/-! ## 1. Eventual periodicity and backward recurrence -/

def EvPeriodic (p : Nat) (f : Nat → Bool) : Prop :=
  ∃ T : Nat, ∀ t : Nat, T ≤ t → f (t + p) = f t

theorem evPeriodic_of_evWhite {p : Nat} {f : Nat → Bool} (hw : EvWhite f) : EvPeriodic p f := by
  obtain ⟨T, hT⟩ := hw
  exact ⟨T, fun t ht => by rw [hT (t + p) (by omega), hT t ht]⟩

theorem D_bwd (j t : Nat) :
    D j t = xor (D (j + 2) (t + 1)) (D (j + 1) t || D (j + 2) t) := by
  have h := D_step j t
  cases a : D j t <;> cases b : D (j + 1) t <;> cases c : D (j + 2) t <;> simp_all

theorem evPeriodic_bwd {p j : Nat}
    (h1 : EvPeriodic p (D (j + 1))) (h2 : EvPeriodic p (D (j + 2))) :
    EvPeriodic p (D j) := by
  obtain ⟨T1, hT1⟩ := h1
  obtain ⟨T2, hT2⟩ := h2
  refine ⟨max T1 T2, fun t ht => ?_⟩
  rw [D_bwd j (t + p), D_bwd j t]
  have h2s : D (j + 2) (t + p + 1) = D (j + 2) (t + 1) := by
    have : t + p + 1 = (t + 1) + p := by omega
    rw [this]; exact hT2 (t + 1) (by omega)
  rw [h2s, hT1 t (by omega), hT2 t (by omega)]

theorem evPeriodic_downward {p : Nat} (T0 : Nat) :
    ∀ j : Nat, EvPeriodic p (D j) → EvPeriodic p (D (j + 1)) →
      ∃ T : Nat, max 1 T0 ≤ T ∧ ∀ m, m ≤ j + 1 → ∀ t, T ≤ t → D m (t + p) = D m t
  | 0, _, _ => by
    refine ⟨max 1 T0, Nat.le_refl _, fun m hm t ht => ?_⟩
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · rw [D_zero, D_zero]
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have h1 : t' + 1 + p = (t' + p) + 1 := by omega
      rw [h1, D_one, D_one]
  | j + 1, h1, h2 => by
    have h0 : EvPeriodic p (D j) := evPeriodic_bwd h1 h2
    obtain ⟨Tprev, hTprev_ge, hTprev⟩ := evPeriodic_downward T0 j h0 h1
    obtain ⟨T2, hT2⟩ := h2
    refine ⟨max Tprev T2, by omega, fun m hm t ht => ?_⟩
    by_cases hle : m ≤ j + 1
    · exact hTprev m hle t (by omega)
    · have hmeq : m = j + 2 := by omega
      subst hmeq
      exact hT2 t (by omega)

/-! ## 2. Pure-Nat period-`P` packing, backward map, and cyclic rotation -/

@[inline] def maskP (P : Nat) : Nat := (1 <<< P) - 1

/-- 1-step forward-time cyclic shift on a `P`-bit word: bit `i` becomes bit `(i + 1) % P`. -/
@[inline] def rotrP (P x : Nat) : Nat :=
  let x' := x &&& maskP P
  ((x' >>> 1) ||| ((x' &&& 1) <<< (P - 1))) &&& maskP P

/-- Packed `2*P`-bit backward map `bwdP P`:
    low `P` bits = `a` (`D (m+1)`), high `P` bits = `b` (`D (m+2)`).
    Produces low `P` bits = `c` (`D m`), high `P` bits = `a` (`D (m+1)`). -/
@[inline] def bwdP (P s : Nat) : Nat :=
  let m := maskP P
  let a := s &&& m
  let b := (s >>> P) &&& m
  let bshift := ((b >>> 1) ||| ((b &&& 1) <<< (P - 1))) &&& m
  let c := (bshift ^^^ (a ||| b)) &&& m
  c ||| (a <<< P)

/-- 1-step forward-time rotation of both `P`-bit halves of a packed `2*P`-bit state. -/
@[inline] def rotP (P s : Nat) : Nat :=
  rotrP P (s &&& maskP P) ||| (rotrP P ((s >>> P) &&& maskP P) <<< P)

/-- Seed edge state for period `P`: all `2*P` bits equal to 1. -/
@[inline] def seedEdgeP (P : Nat) : Nat := (1 <<< (2 * P)) - 1

/-- Pack `n` values `f T, f (T+1), ..., f (T+n-1)` into the low `n` bits of a `Nat`. -/
def packNat (f : Nat → Bool) (T : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => packNat f T n ||| (if f (T + n) then (1 <<< n) else 0)

def pairStateP (P j T : Nat) : Nat :=
  packNat (D j) T P ||| (packNat (D (j + 1)) T P <<< P)

private theorem testBit_maskP (P i : Nat) : (maskP P).testBit i = decide (i < P) := by
  simp [maskP, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

private theorem testBit_seedEdgeP (P i : Nat) : (seedEdgeP P).testBit i = decide (i < 2 * P) := by
  simp [seedEdgeP, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

private theorem testBit_one_shiftLeft (k i : Nat) : (1 <<< k).testBit i = decide (i = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · by_cases heq : i = k
    · subst heq; simp
    · have hne : i - k ≠ 0 := by omega
      have h1 : (1 : Nat).testBit (i - k) = false := by
        cases hm : i - k with
        | zero => omega
        | succ m => simp [Nat.testBit_succ]
      simp [h, heq, h1]
  · have hne : i ≠ k := by omega
    simp [h, hne]

theorem testBit_packNat (f : Nat → Bool) (T : Nat) :
    ∀ n i, (packNat f T n).testBit i = if i < n then f (T + i) else false
  | 0, i => by simp [packNat]
  | n + 1, i => by
    simp only [packNat, Nat.testBit_or, testBit_packNat f T n i]
    by_cases hlt : i < n
    · have hlt' : i < n + 1 := by omega
      have hne : i ≠ n := by omega
      cases f (T + n)
      · simp [hlt, hlt']
      · simp only [↓reduceIte, testBit_one_shiftLeft]; simp [hlt, hlt', hne]
    · by_cases heq : i = n
      · subst heq
        cases f (T + i)
        · simp
        · simp only [↓reduceIte, testBit_one_shiftLeft]; simp
      · have hlt' : ¬ i < n + 1 := by omega
        cases f (T + n)
        · simp [hlt, hlt']
        · simp only [↓reduceIte, testBit_one_shiftLeft]; simp [hlt, hlt', heq]

theorem packNat_lt_two_pow (f : Nat → Bool) (T n : Nat) : packNat f T n < 2 ^ n := by
  induction n with
  | zero => simp [packNat]
  | succ n ih =>
    simp only [packNat]
    have h1 : packNat f T n < 2 ^ (n + 1) := Nat.lt_trans ih (Nat.pow_lt_pow_right (by decide) (by omega))
    cases f (T + n)
    · simpa using h1
    · have h2 : 1 <<< n < 2 ^ (n + 1) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; have := Nat.two_pow_pos n; omega
      exact Nat.or_lt_two_pow h1 h2

theorem testBit_rotrP {P : Nat} (hP : 0 < P) (x i : Nat) :
    (rotrP P x).testBit i = if i < P then x.testBit ((i + 1) % P) else false := by
  simp only [rotrP, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    testBit_maskP]
  by_cases hi : i < P
  · simp only [hi, decide_true, Bool.and_true, ↓reduceIte]
    by_cases hlast : i + 1 < P
    · have hge : ¬ (P - 1 ≤ i) := by omega
      have hmod : (i + 1) % P = i + 1 := Nat.mod_eq_of_lt hlast
      rw [hmod]
      simp [hge, show 1 + i = i + 1 by omega, hlast]
    · have hieq : i = P - 1 := by omega
      have hge : P - 1 ≤ i := by omega
      have hmod : (i + 1) % P = 0 := by
        have : i + 1 = P := by omega
        rw [this, Nat.mod_self]
      rw [hmod]
      have hnot : ¬ (1 + (P - 1) < P) := by omega
      simp [hieq, hnot, Nat.testBit_zero, hP]
  · simp [hi]

theorem testBit_bwdP {P : Nat} (hP : 0 < P) (s i : Nat) :
    (bwdP P s).testBit i =
      if i < P then
        xor (s.testBit (P + (i + 1) % P)) (s.testBit i || s.testBit (P + i))
      else if i < 2 * P then
        s.testBit (i - P)
      else false := by
  have hbshift :
      (((((s >>> P) &&& maskP P) >>> 1) ||| ((((s >>> P) &&& maskP P) &&& 1) <<< (P - 1))) &&& maskP P).testBit i =
      if i < P then s.testBit (P + (i + 1) % P) else false := by
    have h := testBit_rotrP hP (s >>> P) i
    simpa [rotrP, Nat.testBit_shiftRight] using h
  simp only [bwdP, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, testBit_maskP, hbshift]
  by_cases hi : i < P
  · have hge : ¬ (P ≤ i) := by omega
    simp [hi, hge]
  · by_cases hi2 : i < 2 * P
    · have hge : P ≤ i := by omega
      have hsub : i - P < P := by omega
      simp [hi, hi2, hge, hsub]
    · have hge : P ≤ i := by omega
      have hsub : ¬ (i - P < P) := by omega
      simp [hi, hi2, hge, hsub]

theorem testBit_rotP {P : Nat} (hP : 0 < P) (s i : Nat) :
    (rotP P s).testBit i =
      if i < P then s.testBit ((i + 1) % P)
      else if i < 2 * P then s.testBit (P + (i - P + 1) % P)
      else false := by
  simp only [rotP, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_rotrP hP,
    Nat.testBit_and, Nat.testBit_shiftRight, testBit_maskP]
  by_cases hi : i < P
  · have hge : ¬ (P ≤ i) := by omega
    have hmod : (i + 1) % P < P := Nat.mod_lt _ hP
    simp [hi, hge, hmod]
  · by_cases hi2 : i < 2 * P
    · have hge : P ≤ i := by omega
      have hsub : i - P < P := by omega
      have hmod : (i - P + 1) % P < P := Nat.mod_lt _ hP
      simp [hi, hi2, hge, hsub, hmod]
    · have hge : P ≤ i := by omega
      have hsub : ¬ (i - P < P) := by omega
      simp [hi, hi2, hge, hsub]

theorem bwdP_rotP {P : Nat} (hP : 0 < P) (s : Nat) :
    bwdP P (rotP P s) = rotP P (bwdP P s) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_bwdP hP, testBit_rotP hP]
  by_cases hi : i < P
  · have hm1 : (i + 1) % P < P := Nat.mod_lt _ hP
    have hge1 : ¬ (P + (i + 1) % P < P) := by omega
    have hlt2 : P + (i + 1) % P < 2 * P := by omega
    have hge2 : ¬ (P + i < P) := by omega
    have hlt2b : P + i < 2 * P := by omega
    simp [hi, testBit_rotP hP, testBit_bwdP hP, hm1, hge1, hlt2, hge2, hlt2b]
  · by_cases hi2 : i < 2 * P
    · have hsub : i - P < P := by omega
      have hge : ¬ (P + (i - P + 1) % P < P) := by omega
      have hlt : P + (i - P + 1) % P < 2 * P := by have := Nat.mod_lt (i - P + 1) hP; omega
      simp [hi, hi2, hsub, hge, hlt, testBit_rotP hP, testBit_bwdP hP]
    · simp [hi, hi2, testBit_rotP hP]

theorem iter_bwdP_rotP {P : Nat} (hP : 0 < P) (s : Nat) :
    ∀ n, iter (bwdP P) n (rotP P s) = rotP P (iter (bwdP P) n s)
  | 0 => rfl
  | n + 1 => by
    rw [iter_succ, bwdP_rotP hP, iter_bwdP_rotP hP, ← iter_succ]

theorem iter_bwdP_iter_rotP {P : Nat} (hP : 0 < P) (n : Nat) :
    ∀ r s, iter (bwdP P) n (iter (rotP P) r s) = iter (rotP P) r (iter (bwdP P) n s)
  | 0, _ => rfl
  | r + 1, s => by
    rw [iter_succ, iter_bwdP_iter_rotP hP n r (rotP P s), iter_bwdP_rotP hP, ← iter_succ]

theorem rotP_seedEdgeP {P : Nat} (hP : 0 < P) : rotP P (seedEdgeP P) = seedEdgeP P := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_rotP hP, testBit_seedEdgeP]
  by_cases hi : i < P
  · have hm : (i + 1) % P < 2 * P := Nat.lt_trans (Nat.mod_lt _ hP) (by omega)
    simp [hi, testBit_seedEdgeP, hm, show i < 2 * P by omega]
  · by_cases hi2 : i < 2 * P
    · have hm : P + (i - P + 1) % P < 2 * P := by have := Nat.mod_lt (i - P + 1) hP; omega
      simp [hi, hi2, testBit_seedEdgeP, hm]
    · simp [hi, hi2, testBit_seedEdgeP]

theorem iter_rotP_seedEdgeP {P : Nat} (hP : 0 < P) :
    ∀ r, iter (rotP P) r (seedEdgeP P) = seedEdgeP P
  | 0 => rfl
  | r + 1 => by rw [iter_succ, rotP_seedEdgeP hP, iter_rotP_seedEdgeP hP r]

private theorem testBit_lt_two_pow {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) :
    x.testBit i = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx h1)]; rfl

theorem bwdP_lt {P : Nat} (s : Nat) : bwdP P s < 2 ^ (2 * P) := by
  unfold bwdP maskP
  have h1 : (((((s >>> P) &&& ((1 <<< P) - 1)) >>> 1 ||| (((s >>> P) &&& ((1 <<< P) - 1)) &&& 1) <<< (P - 1)) &&& ((1 <<< P) - 1)) ^^^
      (s &&& ((1 <<< P) - 1) ||| (s >>> P) &&& ((1 <<< P) - 1))) &&& ((1 <<< P) - 1) < 2 ^ (2 * P) := by
    have ha : ((((s >>> P) &&& ((1 <<< P) - 1)) >>> 1 ||| (((s >>> P) &&& ((1 <<< P) - 1)) &&& 1) <<< (P - 1)) &&& ((1 <<< P) - 1) ^^^
        (s &&& ((1 <<< P) - 1) ||| (s >>> P) &&& ((1 <<< P) - 1))) &&& ((1 <<< P) - 1) ≤ (1 <<< P) - 1 :=
      Nat.and_le_right
    have hp : (1 <<< P) - 1 < 2 ^ P := by simp [Nat.shiftLeft_eq]; exact Nat.sub_lt (Nat.two_pow_pos P) (by decide)
    exact Nat.lt_of_le_of_lt ha (Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega)))
  have h2 : (s &&& ((1 <<< P) - 1)) <<< P < 2 ^ (2 * P) := by
    have ha : s &&& ((1 <<< P) - 1) < 2 ^ P := by
      have hle : s &&& ((1 <<< P) - 1) ≤ (1 <<< P) - 1 := Nat.and_le_right
      have hp : (1 <<< P) - 1 < 2 ^ P := by simp [Nat.shiftLeft_eq]; exact Nat.sub_lt (Nat.two_pow_pos P) (by decide)
      exact Nat.lt_of_le_of_lt hle hp
    rw [Nat.shiftLeft_eq, show 2 * P = P + P by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos P)
  exact Nat.or_lt_two_pow h1 h2

theorem iter_bwdP_lt {P : Nat} : ∀ n s, s < 2 ^ (2 * P) → iter (bwdP P) n s < 2 ^ (2 * P)
  | 0, _, hs => hs
  | n + 1, s, _ => iter_bwdP_lt n (bwdP P s) (bwdP_lt s)

theorem testBit_iter_rotP {P : Nat} (hP : 0 < P) :
    ∀ r s, s < 2 ^ (2 * P) → ∀ i, (iter (rotP P) r s).testBit i =
      if i < P then s.testBit ((i + r) % P)
      else if i < 2 * P then s.testBit (P + (i - P + r) % P)
      else false
  | 0, s, hs, i => by
    simp only [iter, Nat.add_zero]
    by_cases hi : i < P
    · simp [hi, Nat.mod_eq_of_lt hi]
    · by_cases hi2 : i < 2 * P
      · have hsub : i - P < P := by omega
        have hadd : P + (i - P) = i := by omega
        simp [hi, hi2, Nat.mod_eq_of_lt hsub, hadd]
      · simp only [hi, hi2, ↓reduceIte]
        exact testBit_lt_two_pow hs (by omega)
  | r + 1, s, hs, i => by
    rw [iter_succ_right, testBit_rotP hP]
    by_cases hi : i < P
    · have hm : (i + 1) % P < P := Nat.mod_lt _ hP
      simp only [hi, ↓reduceIte, testBit_iter_rotP hP r s hs, hm]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    · by_cases hi2 : i < 2 * P
      · have hge : ¬ (P + (i - P + 1) % P < P) := by omega
        have hlt : P + (i - P + 1) % P < 2 * P := by have := Nat.mod_lt (i - P + 1) hP; omega
        simp only [hi, hi2, ↓reduceIte, testBit_iter_rotP hP r s hs, hge, hlt, Nat.add_sub_cancel_left]
        congr 2
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      · simp [hi, hi2]

theorem iter_rotP_eq_seedEdgeP_iff {P : Nat} (hP : 0 < P) {r s : Nat} (hs : s < 2 ^ (2 * P)) :
    iter (rotP P) r s = seedEdgeP P ↔ s = seedEdgeP P := by
  constructor
  · intro heq
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_seedEdgeP]
    by_cases hi : i < P
    · let k := (i + (P - r % P)) % P
      have hk : k < P := Nat.mod_lt _ hP
      have hkr : (k + r) % P = i := by
        have h1 : (k + r) % P = (i + (P - r % P) + r % P) % P := by
          simp only [k]
          rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (i + (P - r % P)) (r % P), Nat.mod_mod]
        have hle : r % P ≤ P := Nat.le_of_lt (Nat.mod_lt r hP)
        have h2 : i + (P - r % P) + r % P = i + P := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hbit := congrArg (fun x => x.testBit k) heq
      rw [testBit_iter_rotP hP r s hs k, testBit_seedEdgeP] at hbit
      simp only [hk, ↓reduceIte, hkr, show k < 2 * P by omega, decide_true] at hbit
      simp [hbit, show i < 2 * P by omega]
    · by_cases hi2 : i < 2 * P
      · let d := i - P
        have hd : d < P := by omega
        let k := (d + (P - r % P)) % P
        have hk : k < P := Nat.mod_lt _ hP
        have hkr : (k + r) % P = d := by
          have h1 : (k + r) % P = (d + (P - r % P) + r % P) % P := by
            simp only [k]
            rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (d + (P - r % P)) (r % P), Nat.mod_mod]
          have hle : r % P ≤ P := Nat.le_of_lt (Nat.mod_lt r hP)
          have h2 : d + (P - r % P) + r % P = d + P := by omega
          rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
        have hbit := congrArg (fun x => x.testBit (P + k)) heq
        rw [testBit_iter_rotP hP r s hs (P + k), testBit_seedEdgeP] at hbit
        have hge : ¬ (P + k < P) := by omega
        have hlt2 : P + k < 2 * P := by omega
        simp only [hge, hlt2, ↓reduceIte, Nat.add_sub_cancel_left, hkr, decide_true] at hbit
        have hPi : P + d = i := by omega
        rw [hPi] at hbit
        simp [hbit, hi2]
      · simp only [hi2, decide_false]
        exact testBit_lt_two_pow hs (by omega)
  · intro heq; subst heq; exact iter_rotP_seedEdgeP hP r

/-! ## 3. Connecting single-seed diagonals `D j` to `bwdP P` -/

theorem pairStateP_zero {P T : Nat} (hT : 1 ≤ T) : pairStateP P 0 T = seedEdgeP P := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [pairStateP, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_packNat, testBit_seedEdgeP]
  by_cases hi : i < P
  · have hge : ¬ (P ≤ i) := by omega
    simp [hi, hge, D_zero, show i < 2 * P by omega]
  · by_cases hi2 : i < 2 * P
    · have hge : P ≤ i := by omega
      have hsub : i - P < P := by omega
      obtain ⟨t', ht'⟩ : ∃ t', T + (i - P) = t' + 1 := ⟨T + (i - P) - 1, by omega⟩
      simp [hi, hi2, hge, hsub, ht', D_one]
    · have hge : P ≤ i := by omega
      have hsub : ¬ (i - P < P) := by omega
      simp [hi, hi2, hge, hsub]

theorem bwdP_pairStateP {P : Nat} (hP : 0 < P) (m T : Nat)
    (hper : D (m + 2) (T + P) = D (m + 2) T) :
    bwdP P (pairStateP P (m + 1) T) = pairStateP P m T := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_bwdP hP]
  simp only [pairStateP, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_packNat]
  by_cases hi : i < P
  · have hge : ¬ (P ≤ i) := by omega
    have hge1 : ¬ (P + (i + 1) % P < P) := by omega
    have hge2 : ¬ (P + i < P) := by omega
    have hm : (i + 1) % P < P := Nat.mod_lt _ hP
    simp only [hi, hge, hge1, hge2, hm, ↓reduceIte, Bool.or_false, Bool.false_or,
      decide_false, Bool.false_and, Nat.le_add_right, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
    rw [D_bwd m (T + i)]
    congr 1
    by_cases hlast : i + 1 < P
    · rw [Nat.mod_eq_of_lt hlast, show T + (i + 1) = T + i + 1 by omega]
    · have hieq : i + 1 = P := by omega
      rw [hieq, Nat.mod_self, Nat.add_zero, show T + i + 1 = T + P by omega]
      exact hper.symm
  · by_cases hi2 : i < 2 * P
    · have hge : P ≤ i := by omega
      have hsub : i - P < P := by omega
      have hge' : ¬ (P ≤ i - P) := by omega
      simp [hi, hi2, hge, hsub, hge']
    · have hge : P ≤ i := by omega
      have hsub : ¬ (i - P < P) := by omega
      simp [hi, hi2, hge, hsub]

theorem iter_bwdP_pairStateP {P : Nat} (hP : 0 < P) (T : Nat) :
    ∀ j : Nat, (∀ m, m < j → D (m + 2) (T + P) = D (m + 2) T) →
      iter (bwdP P) j (pairStateP P j T) = pairStateP P 0 T
  | 0, _ => rfl
  | j + 1, hper => by
    rw [iter_succ, bwdP_pairStateP hP j T (hper j (Nat.lt_succ_self j))]
    exact iter_bwdP_pairStateP hP T j (fun m hm => hper m (Nat.lt_trans hm (Nat.lt_succ_self j)))

/-- Packed word `w` (low `P` bits) represents a periodic tail of `D (j + 1)` up to time shift. -/
def TailIsShiftOfNat (j P w : Nat) : Prop :=
  ∃ T0 r : Nat, ∀ t : Nat, T0 ≤ t → D (j + 1) t = w.testBit ((t + r) % P)

/-- **Seed-edge necessity for general period `P ≥ 1`:**
    if `EvWhite (D j)` and `TailIsShiftOfNat j P w`, then there is a rotation `r` such that
    `j` backward steps from `iter (rotP P) r ((w &&& maskP P) <<< P)` reach `seedEdgeP P`. -/
theorem seed_reaches_edgeP_of_tail {P j w : Nat} (hP : 0 < P)
    (hw : EvWhite (D j)) (htail : TailIsShiftOfNat j P w) :
    ∃ r : Nat, iter (bwdP P) j (iter (rotP P) r ((w &&& maskP P) <<< P)) = seedEdgeP P := by
  obtain ⟨Tw, hTw⟩ := hw
  obtain ⟨T0, r0, hT0⟩ := htail
  have hper1 : EvPeriodic P (D (j + 1)) := ⟨T0, fun t ht => by
    rw [hT0 (t + P) (by omega), hT0 t ht]
    congr 1
    rw [show t + P + r0 = (t + r0) + P by omega, Nat.add_mod_right]⟩
  have hper0 : EvPeriodic P (D j) := evPeriodic_of_evWhite ⟨Tw, hTw⟩
  obtain ⟨T, hT_ge, hT⟩ := evPeriodic_downward (p := P) (max Tw T0) j hper0 hper1
  have hreach : iter (bwdP P) j (pairStateP P j T) = seedEdgeP P := by
    rw [iter_bwdP_pairStateP hP T j (fun m hm => hT (m + 2) (by omega) T (Nat.le_refl T))]
    exact pairStateP_zero (by omega)
  refine ⟨T + r0, ?_⟩
  have hpair_eq : pairStateP P j T = iter (rotP P) (T + r0) ((w &&& maskP P) <<< P) := by
    have hbase_lt : (w &&& maskP P) <<< P < 2 ^ (2 * P) := by
      have ha : w &&& maskP P < 2 ^ P := by
        have hle : w &&& maskP P ≤ maskP P := Nat.and_le_right
        have hp : maskP P < 2 ^ P := by simp [maskP, Nat.shiftLeft_eq]; exact Nat.sub_lt (Nat.two_pow_pos P) (by decide)
        exact Nat.lt_of_le_of_lt hle hp
      rw [Nat.shiftLeft_eq, show 2 * P = P + P by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos P)
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_iter_rotP hP (T + r0) _ hbase_lt i]
    simp only [pairStateP, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_packNat, Nat.testBit_and, testBit_maskP]
    by_cases hi : i < P
    · have hge : ¬ (P ≤ i) := by omega
      have hge' : ¬ (P ≤ (i + (T + r0)) % P) := by have := Nat.mod_lt (i + (T + r0)) hP; omega
      simp [hi, hge, hge', hTw (T + i) (by omega)]
    · by_cases hi2 : i < 2 * P
      · have hge : P ≤ i := by omega
        have hsub : i - P < P := by omega
        have hmod_lt : (i - P + (T + r0)) % P < P := Nat.mod_lt _ hP
        simp only [hi, hi2, hge, hsub, hmod_lt, ↓reduceIte, Bool.false_or, decide_true, Bool.true_and,
          Nat.le_add_right, Nat.add_sub_cancel_left]
        rw [Bool.and_true, hT0 (T + (i - P)) (by omega)]
        congr 1
        rw [show T + (i - P) + r0 = i - P + (T + r0) by omega]
      · have hge : P ≤ i := by omega
        have hsub : ¬ (i - P < P) := by omega
        simp [hi, hi2, hge, hsub]
  rw [← hpair_eq]
  exact hreach

/-- Rotation-free necessity: `j` backward steps from the canonical unrotated start state reach `seedEdgeP P`. -/
theorem seed_reaches_edgeP_canonical {P j w : Nat} (hP : 0 < P)
    (hw : EvWhite (D j)) (htail : TailIsShiftOfNat j P w) :
    iter (bwdP P) j ((w &&& maskP P) <<< P) = seedEdgeP P := by
  obtain ⟨r, hr⟩ := seed_reaches_edgeP_of_tail hP hw htail
  rw [iter_bwdP_iter_rotP hP] at hr
  have hbase_lt : (w &&& maskP P) <<< P < 2 ^ (2 * P) := by
    have ha : w &&& maskP P < 2 ^ P := by
      have hle : w &&& maskP P ≤ maskP P := Nat.and_le_right
      have hp : maskP P < 2 ^ P := by simp [maskP, Nat.shiftLeft_eq]; exact Nat.sub_lt (Nat.two_pow_pos P) (by decide)
      exact Nat.lt_of_le_of_lt hle hp
    rw [Nat.shiftLeft_eq, show 2 * P = P + P by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos P)
  exact (iter_rotP_eq_seedEdgeP_iff hP (iter_bwdP_lt j _ hbase_lt)).mp hr

/-! ## 4. Orbit repeat criterion & unique-hit criterion -/

/-- If `iter f mu s = iter f (mu + lam) s` with `0 < lam`, every iterate `iter f n s` equals
    some iterate `iter f k s` with `k < mu + lam`. -/
theorem iter_reduce_lasso {f : Nat → Nat} {s mu lam : Nat}
    (hlam : 0 < lam) (hrep : iter f mu s = iter f (mu + lam) s) :
    ∀ n : Nat, ∃ k : Nat, k < mu + lam ∧ iter f n s = iter f k s := by
  have hper : ∀ m : Nat, iter f (mu + m + lam) s = iter f (mu + m) s := by
    intro m
    rw [show mu + m + lam = (mu + lam) + m by omega, iter_add, ← hrep, ← iter_add]
  intro n
  by_cases hlt : n < mu + lam
  · exact ⟨n, hlt, rfl⟩
  · refine ⟨mu + (n - mu) % lam, by have := Nat.mod_lt (n - mu) hlam; omega, ?_⟩
    have hq : ∀ q r, iter f (mu + (r + q * lam)) s = iter f (mu + r) s := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        rw [Nat.succ_mul, show mu + (r + (q * lam + lam)) = mu + (r + q * lam) + lam by omega, hper, ih]
    have hdm := Nat.div_add_mod (n - mu) lam
    have hn : n = mu + ((n - mu) % lam + ((n - mu) / lam) * lam) := by
      rw [Nat.mul_comm] at hdm; omega
    have h1 : iter f n s = iter f (mu + ((n - mu) % lam + ((n - mu) / lam) * lam)) s := congrArg (fun k => iter f k s) hn
    rw [h1]
    exact hq ((n - mu) / lam) ((n - mu) % lam)

theorem repeat_before_edge_never_reaches {f : Nat → Nat} {edge s mu lam : Nat}
    (hlam : 0 < lam) (hrep : iter f mu s = iter f (mu + lam) s)
    (hno : ∀ k, k < mu + lam → iter f k s ≠ edge) :
    ∀ n : Nat, iter f n s ≠ edge := by
  intro n
  obtain ⟨k, hk, heq⟩ := iter_reduce_lasso hlam hrep n
  rw [heq]; exact hno k hk

theorem unique_edge_hit_before_repeat {f : Nat → Nat} {edge s hit mu lam : Nat}
    (hlam : 0 < lam) (hhit : hit < mu) (hrep : iter f mu s = iter f (mu + lam) s)
    (hno : ∀ k, k < mu + lam → k ≠ hit → iter f k s ≠ edge) :
    ∀ n : Nat, iter f n s = edge → n = hit := by
  intro n hn
  by_cases hge : mu ≤ n
  · exfalso
    have hper : ∀ m : Nat, iter f (mu + m + lam) s = iter f (mu + m) s := by
      intro m
      rw [show mu + m + lam = (mu + lam) + m by omega, iter_add, ← hrep, ← iter_add]
    have hq : ∀ q r, iter f (mu + (r + q * lam)) s = iter f (mu + r) s := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        rw [Nat.succ_mul, show mu + (r + (q * lam + lam)) = mu + (r + q * lam) + lam by omega, hper, ih]
    have hdm := Nat.div_add_mod (n - mu) lam
    have hneq : n = mu + ((n - mu) % lam + ((n - mu) / lam) * lam) := by
      rw [Nat.mul_comm] at hdm; omega
    have hred : iter f n s = iter f (mu + (n - mu) % lam) s := by
      rw [congrArg (fun k => iter f k s) hneq]
      exact hq ((n - mu) / lam) ((n - mu) % lam)
    rw [hred] at hn
    exact hno (mu + (n - mu) % lam) (by have := Nat.mod_lt (n - mu) hlam; omega) (by omega) hn
  · by_cases heq : n = hit
    · exact heq
    · exfalso; exact hno n (by omega) heq hn

/-! ## 5. Tail-recursive kernel checkers `checkBwdKill` and `checkBwdUniqueHit` -/

def checkNoEdgeGo (P edge : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, cur => (cur != edge) && checkNoEdgeGo P edge steps (bwdP P cur)

theorem checkNoEdgeGo_sound (P edge : Nat) :
    ∀ steps cur, checkNoEdgeGo P edge steps cur = true →
      ∀ k, k < steps → iter (bwdP P) k cur ≠ edge
  | 0, _, _, _, hk => by omega
  | steps + 1, cur, h, 0, _ => by
    simp only [checkNoEdgeGo, Bool.and_eq_true, bne_iff_ne] at h
    exact h.1
  | steps + 1, cur, h, k + 1, hk => by
    simp only [checkNoEdgeGo, Bool.and_eq_true, bne_iff_ne] at h
    rw [iter_succ]
    exact checkNoEdgeGo_sound P edge steps (bwdP P cur) h.2 k (by omega)

def checkBwdKill (P w mu lam : Nat) : Bool :=
  decide (0 < P) && decide (0 < lam) &&
  let s0 := (w &&& maskP P) <<< P
  let edge := seedEdgeP P
  let sMu := iter (bwdP P) mu s0
  checkNoEdgeGo P edge mu s0 &&
  checkNoEdgeGo P edge lam sMu &&
  (sMu == iter (bwdP P) lam sMu)

theorem checkBwdKill_sound {P w mu lam j : Nat}
    (hck : checkBwdKill P w mu lam = true)
    (hw : EvWhite (D j)) (htail : TailIsShiftOfNat j P w) : False := by
  simp only [checkBwdKill, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  rcases hck with ⟨⟨hP, hlam⟩, ⟨⟨hno1, hno2⟩, hrep⟩⟩
  have hrep' : iter (bwdP P) mu ((w &&& maskP P) <<< P) = iter (bwdP P) (mu + lam) ((w &&& maskP P) <<< P) := by
    rw [iter_add]; exact hrep
  have hno_all : ∀ k, k < mu + lam → iter (bwdP P) k ((w &&& maskP P) <<< P) ≠ seedEdgeP P := by
    intro k hk
    by_cases hlt : k < mu
    · exact checkNoEdgeGo_sound P (seedEdgeP P) mu _ hno1 k hlt
    · have hk' : k = mu + (k - mu) := by omega
      rw [hk', iter_add]
      exact checkNoEdgeGo_sound P (seedEdgeP P) lam _ hno2 (k - mu) (by omega)
  exact repeat_before_edge_never_reaches hlam hrep' hno_all j
    (seed_reaches_edgeP_canonical hP hw htail)

def checkBwdUniqueHit (P w hit mu lam : Nat) : Bool :=
  decide (0 < P) && decide (0 < lam) && decide (hit < mu) &&
  let s0 := (w &&& maskP P) <<< P
  let edge := seedEdgeP P
  let sHit := iter (bwdP P) hit s0
  let sMu := iter (bwdP P) (mu - hit) sHit
  checkNoEdgeGo P edge hit s0 &&
  (sHit == edge) &&
  checkNoEdgeGo P edge (mu - hit - 1 + lam) (bwdP P sHit) &&
  (sMu == iter (bwdP P) lam sMu)

theorem checkBwdUniqueHit_sound {P w hit mu lam j : Nat}
    (hck : checkBwdUniqueHit P w hit mu lam = true)
    (hw : EvWhite (D j)) (htail : TailIsShiftOfNat j P w) : j = hit := by
  simp only [checkBwdUniqueHit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  rcases hck with ⟨⟨⟨hP, hlam⟩, hhit⟩, ⟨⟨⟨hno1, _⟩, hno2⟩, hrep⟩⟩
  have hsmu : iter (bwdP P) (mu - hit) (iter (bwdP P) hit ((w &&& maskP P) <<< P)) =
      iter (bwdP P) mu ((w &&& maskP P) <<< P) := by
    rw [← iter_add, show hit + (mu - hit) = mu by omega]
  have hrep' : iter (bwdP P) mu ((w &&& maskP P) <<< P) = iter (bwdP P) (mu + lam) ((w &&& maskP P) <<< P) := by
    rw [iter_add, ← hsmu]; exact hrep
  have hno_all : ∀ k, k < mu + lam → k ≠ hit → iter (bwdP P) k ((w &&& maskP P) <<< P) ≠ seedEdgeP P := by
    intro k hk hne
    by_cases hlt : k < hit
    · exact checkNoEdgeGo_sound P (seedEdgeP P) hit _ hno1 k hlt
    · have hkgt : hit < k := by omega
      have hkeq : k = (hit + 1) + (k - hit - 1) := by omega
      rw [hkeq, iter_add, iter_succ_right]
      exact checkNoEdgeGo_sound P (seedEdgeP P) (mu - hit - 1 + lam) _ hno2 (k - hit - 1) (by omega)
  exact unique_edge_hit_before_repeat hlam hhit hrep' hno_all j
    (seed_reaches_edgeP_canonical hP hw htail)

end Rule30BackwardWalk
end Ruliology.CellularAutomata
