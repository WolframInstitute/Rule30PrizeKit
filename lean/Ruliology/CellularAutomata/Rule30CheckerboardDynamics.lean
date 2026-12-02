module

public import Ruliology.CellularAutomata.Rule30CheckerboardLock

/-!
# Checkerboard frontier dynamics: exact 3-step lock converse, right-edge velocity, and orbit injectivity

- `three_step_max_shift_forces_lock_and_two_step_counterexample`: proves the sharp `3`-step (`12`-cell)
  converse of `Rule30CheckerboardLock.Lock` alongside an explicit `2`-step (`8`-cell) counterexample.
- `max_speed_orbit_forces_lock_all_t`, `zbl_max_speed_forces_zlock_all_t`: all-`t >= 3` maximal-speed
  orbit locking on `Int` (`evol`) and on `Rule30ZeroBoundary.zrow` (`ZLock`, converse to `agrees_pre_run`).
- `right_defect_exact_velocity_backward_and_forward`, `finPert_unique_periodic_and_aperiodic_orbits`:
  exact unit velocity (`-1` backward, `+1` forward) of the rightmost checkerboard defect, proving every
  non-trivial `FinPert` orbit is strictly injective and `cb` is the unique eventually-periodic `FinPert`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CheckerboardDynamics
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30CheckerboardLock
/-! ### 1. Exact 3-step maximal-speed converse of `Lock` and sharp 2-step counterexample -/

private theorem rule_eq_xor_or_cd (a b c : Bool) : rule a b c = xor a (b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem evol_zero_cd (x : Int -> Bool) (p : Int) : evol x 0 p = x p := rfl
private theorem evol_succ_cd (x : Int -> Bool) (n : Nat) (p : Int) :
    evol x (n + 1) p = rule (evol x n (p - 1)) (evol x n p) (evol x n (p + 1)) := rfl

private theorem evol_add_cd : forall (s d : Nat) (x : Int -> Bool) (i : Int),
    evol (evol x s) d i = evol x (s + d) i
  | s, 0, x, i => by rw [evol_zero_cd, Nat.add_zero]
  | s, d + 1, x, i => by
      rw [evol_succ_cd, evol_add_cd s d x (i - 1), evol_add_cd s d x i,
          evol_add_cd s d x (i + 1), Nat.add_succ, ← evol_succ_cd]

private theorem evol_cone_eq : forall (t : Nat) (x y : Int -> Bool) (i : Int),
    (forall q : Int, i - (t : Int) ≤ q -> q ≤ i + (t : Int) -> x q = y q) ->
    evol x t i = evol y t i
  | 0, x, y, i, h => by rw [evol_zero_cd, evol_zero_cd]; exact h i (by omega) (by omega)
  | t + 1, x, y, i, h => by
      rw [evol_succ_cd, evol_succ_cd,
          evol_cone_eq t x y (i - 1) (fun q h1 h2 => h q (by omega) (by omega)),
          evol_cone_eq t x y i (fun q h1 h2 => h q (by omega) (by omega)),
          evol_cone_eq t x y (i + 1) (fun q h1 h2 => h q (by omega) (by omega))]

private theorem evol_shift_int (S : Int) (x : Int -> Bool) : forall (t : Nat) (i : Int),
    evol (fun q => x (S + q)) t i = evol x t (S + i)
  | 0, i => by rw [evol_zero_cd, evol_zero_cd]
  | t + 1, i => by
      rw [evol_succ_cd, evol_succ_cd,
          evol_shift_int S x t (i - 1), evol_shift_int S x t i, evol_shift_int S x t (i + 1)]
      have e1 : S + (i - 1) = S + i - 1 := by omega
      have e2 : S + (i + 1) = S + i + 1 := by omega
      rw [e1, e2]

/-- Bitwise 1-step Rule 30 cone contraction `w ^^^ ((w / 2) ||| (w / 4))`. -/
def stepConeBits (w : Nat) : Nat := w ^^^ ((w / 2) ||| (w / 4))

private theorem stepConeBits_testBit (w k : Nat) :
    (stepConeBits w).testBit k = rule (w.testBit k) (w.testBit (k + 1)) (w.testBit (k + 2)) := by
  unfold stepConeBits
  have h4 : w / 4 = w / 2 / 2 := by omega
  rw [h4, Nat.testBit_xor, Nat.testBit_or, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, rule_eq_xor_or_cd]

private def packWin : Nat -> (Nat -> Bool) -> Nat
  | 0, _ => 0
  | n + 1, f => 2 * packWin n (fun k => f (k + 1)) + (if f 0 then 1 else 0)

private theorem packWin_lt : forall (n : Nat) (f : Nat -> Bool), packWin n f < 2 ^ n
  | 0, _ => by simp [packWin]
  | n + 1, f => by
      have ih := packWin_lt n (fun k => f (k + 1))
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      cases h : f 0 <;> simp [packWin, h] <;> omega

private theorem packWin_bits : forall (n : Nat) (f : Nat -> Bool) (k : Nat), k < n ->
    (packWin n f).testBit k = f k
  | 0, _, _, hk => by omega
  | n + 1, f, 0, _ => by cases h : f 0 <;> simp [packWin, h, Nat.testBit_zero]
  | n + 1, f, k + 1, hk => by
      rw [Nat.testBit_succ]
      have hd : packWin (n + 1) f / 2 = packWin n (fun j => f (j + 1)) := by
        cases h : f 0 <;> simp [packWin, h] <;> omega
      rw [hd]; exact packWin_bits n (fun j => f (j + 1)) k (by omega)

/-- Bounded universal check over `0 .. n - 1`. -/
def allBelowCD : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => true
  | n + 1, p => p n && allBelowCD n p

private theorem allBelowCD_iff : forall (n : Nat) (p : Nat -> Bool),
    allBelowCD n p = true ↔ (forall k : Nat, k < n -> p k = true)
  | 0, _ => by simp [allBelowCD]
  | n + 1, p => by
      simp only [allBelowCD, Bool.and_eq_true, allBelowCD_iff n p]
      constructor
      · rintro ⟨hn, hlt⟩ k hk
        by_cases h : k = n
        · subst h; exact hn
        · exact hlt k (by omega)
      · intro h; exact ⟨h n (by omega), fun k hk => h k (by omega)⟩

/-- Kernel check predicate for all 15-bit frontier windows `x[-12 .. 2]` shielded by `cb` on `< -12`. -/
def checkMask3 (m : Nat) : Bool :=
  let r0 := 8 * m + 5
  let r3 := stepConeBits (stepConeBits (stepConeBits r0))
  let cleanOut := (List.range 12).all (fun k => r3.testBit k == decide (k % 2 = 1))
  let dirtyFront := (m.testBit 0 != false) || (m.testBit 1 != true)
  let lk0 := (List.range 10).all (fun k => m.testBit k == xor (decide (k % 2 = 1)) (letter false k))
  let lk1 := (List.range 10).all (fun k => m.testBit k == xor (decide (k % 2 = 1)) (letter true k))
  (!cleanOut) || (!dirtyFront) || (m.testBit 0 && (lk0 || lk1))

private theorem checkMask3_cert : allBelowCD 32768 checkMask3 = true := by decide +kernel

private theorem three_step_lock_zero (x : Int -> Bool)
    (hclean : forall i : Int, i < 0 -> evol x 3 i = cb i)
    (hfront : x (-12) ≠ cb (-12) ∨ x (-11) ≠ cb (-11)) :
    x (-12) = !cb (-12) ∧ Lock x (-12) := by
  have h2 : forall i : Int, i < -4 -> evol x 2 i = cb i := fun i hi =>
    pre_clean_left (evol x 2) (evol x 3) 0 ((preAll_evol x 2).pre (0 - 1)) hclean i (by omega)
  have h1 : forall i : Int, i < -8 -> evol x 1 i = cb i := fun i hi =>
    pre_clean_left (evol x 1) (evol x 2) (-4) ((preAll_evol x 1).pre (-4 - 1)) h2 i (by omega)
  have h0 : forall i : Int, i < -12 -> x i = cb i := fun i hi => by
    have hp := pre_clean_left (evol x 0) (evol x 1) (-8) ((preAll_evol x 0).pre (-8 - 1)) h1 i (by omega)
    simpa [evol_zero_cd] using hp
  let m := packWin 15 (fun j => x (-12 + (j : Int)))
  have hm_lt : m < 32768 := packWin_lt 15 _
  have hm_bits : forall j : Nat, j < 15 -> m.testBit j = x (-12 + (j : Int)) := packWin_bits 15 _
  have hr0_eq : 8 * m + 5 = packWin 18 (fun k => x (-15 + (k : Int))) := by
    have c15 : cb (-15) = true := by decide
    have c14 : cb (-14) = false := by decide
    have c13 : cb (-13) = true := by decide
    have xm15 : x (-15) = true := (h0 (-15) (by omega)).trans c15
    have xm14 : x (-14) = false := (h0 (-14) (by omega)).trans c14
    have xm13 : x (-13) = true := (h0 (-13) (by omega)).trans c13
    have p18 : packWin 18 (fun k => x (-15 + (k : Int))) =
        2 * (2 * (2 * packWin 15 (fun k => x (-15 + ((k + 1 + 1 + 1 : Nat) : Int))) +
          (if x (-15 + ((2 : Nat) : Int)) then 1 else 0)) +
          (if x (-15 + ((1 : Nat) : Int)) then 1 else 0)) +
          (if x (-15 + ((0 : Nat) : Int)) then 1 else 0) := rfl
    have hsh3 : (fun k : Nat => x (-15 + ((k + 1 + 1 + 1 : Nat) : Int))) =
        (fun j : Nat => x (-12 + (j : Int))) := by funext j; exact congrArg x (by omega)
    have a0 : -15 + ((0 : Nat) : Int) = -15 := rfl
    have a1 : -15 + ((1 : Nat) : Int) = -14 := rfl
    have a2 : -15 + ((2 : Nat) : Int) = -13 := rfl
    rw [p18, hsh3, a0, a1, a2, xm15, xm14, xm13]
    show 8 * m + 5 = 2 * (2 * (2 * m + 1) + 0) + 1; omega
  have hr0_b : forall k : Nat, k < 18 -> (8 * m + 5).testBit k = x (-15 + (k : Int)) := by
    intro k hk; rw [hr0_eq]; exact packWin_bits 18 _ k hk
  have hr1_b : forall k : Nat, k < 16 -> (stepConeBits (8 * m + 5)).testBit k = evol x 1 (-14 + (k : Int)) := by
    intro k hk
    have e1 : -14 + (k : Int) - 1 = -15 + (k : Int) := by omega
    have e2 : -14 + (k : Int) = -15 + ((k + 1 : Nat) : Int) := by omega
    have e3 : -14 + (k : Int) + 1 = -15 + ((k + 2 : Nat) : Int) := by omega
    rw [stepConeBits_testBit, hr0_b k (by omega), hr0_b (k + 1) (by omega), hr0_b (k + 2) (by omega),
        evol_succ_cd x 0 (-14 + (k : Int)), evol_zero_cd, evol_zero_cd, evol_zero_cd, e1, e3, e2]
  have hr2_b : forall k : Nat, k < 14 ->
      (stepConeBits (stepConeBits (8 * m + 5))).testBit k = evol x 2 (-13 + (k : Int)) := by
    intro k hk
    have e1 : -13 + (k : Int) - 1 = -14 + (k : Int) := by omega
    have e2 : -13 + (k : Int) = -14 + ((k + 1 : Nat) : Int) := by omega
    have e3 : -13 + (k : Int) + 1 = -14 + ((k + 2 : Nat) : Int) := by omega
    rw [stepConeBits_testBit, hr1_b k (by omega), hr1_b (k + 1) (by omega), hr1_b (k + 2) (by omega),
        evol_succ_cd x 1 (-13 + (k : Int)), e1, e3, e2]
  have hr3_b : forall k : Nat, k < 12 ->
      (stepConeBits (stepConeBits (stepConeBits (8 * m + 5)))).testBit k = evol x 3 (-12 + (k : Int)) := by
    intro k hk
    have e1 : -12 + (k : Int) - 1 = -13 + (k : Int) := by omega
    have e2 : -12 + (k : Int) = -13 + ((k + 1 : Nat) : Int) := by omega
    have e3 : -12 + (k : Int) + 1 = -13 + ((k + 2 : Nat) : Int) := by omega
    rw [stepConeBits_testBit, hr2_b k (by omega), hr2_b (k + 1) (by omega), hr2_b (k + 2) (by omega),
        evol_succ_cd x 2 (-12 + (k : Int)), e1, e3, e2]
  have hcert := (allBelowCD_iff 32768 checkMask3).mp checkMask3_cert m hm_lt
  unfold checkMask3 at hcert; dsimp only at hcert
  have hcl_true : ((List.range 12).all (fun k =>
      (stepConeBits (stepConeBits (stepConeBits (8 * m + 5)))).testBit k == decide (k % 2 = 1))) = true := by
    rw [List.all_eq_true]; intro k hk
    have hkl : k < 12 := List.mem_range.mp hk
    rw [hr3_b k hkl, hclean (-12 + (k : Int)) (by omega), cb_even_add (-12) (by decide), cb_nat, beq_self_eq_true]
  have hdf_true : ((m.testBit 0 != false) || (m.testBit 1 != true)) = true := by
    rw [hm_bits 0 (by decide), hm_bits 1 (by decide)]
    have c12 : cb (-12) = false := by decide
    have c11 : cb (-11) = true := by decide
    rw [c12, c11] at hfront
    have e0 : -12 + ((0 : Nat) : Int) = -12 := rfl
    have e1 : -12 + ((1 : Nat) : Int) = -11 := rfl
    rw [e0, e1]
    cases hx12 : x (-12) <;> cases hx11 : x (-11) <;> simp_all
  rw [hcl_true, hdf_true] at hcert
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hcert
  have hx12_t : x (-12) = !cb (-12) := by
    have hb0 := hcert.1; rw [hm_bits 0 (by decide)] at hb0
    have e0 : -12 + ((0 : Nat) : Int) = -12 := rfl
    have c12 : cb (-12) = false := by decide
    rw [e0] at hb0; rw [hb0, c12]; rfl
  refine ⟨hx12_t, ?_⟩
  rcases hcert.2 with hlk0 | hlk1
  · refine ⟨false, by decide, h0, fun k hk => ?_⟩
    have hk_eq := List.all_eq_true.mp hlk0 k (List.mem_range.mpr hk)
    rw [beq_iff_eq, hm_bits k (by omega)] at hk_eq
    rw [hk_eq, cb_even_add (-12) (by decide), cb_nat]
  · refine ⟨true, by decide, h0, fun k hk => ?_⟩
    have hk_eq := List.all_eq_true.mp hlk1 k (List.mem_range.mpr hk)
    rw [beq_iff_eq, hm_bits k (by omega)] at hk_eq
    rw [hk_eq, cb_even_add (-12) (by decide), cb_nat]

/-- Explicit 2-step counterexample (`1101101110` on `-8 .. 1`) achieving `-8` shift without `Lock`. -/
def twoStepNonLock (i : Int) : Bool :=
  if -8 ≤ i ∧ i ≤ 1 then
    xor (cb i) ([true, true, false, true, true, false, true, true, true, false].getD (i + 8).toNat false)
  else cb i

/-- **Exact 3-Step Maximal-Speed Converse of `Lock` & Sharp 2-Step Counterexample (`three_step_max_shift_forces_lock_and_two_step_counterexample`):**
1. For **every** `x : Int -> Bool` and **every** even `L : Int`, if `forall i < L, evol x 3 i = cb i`
   and `x (L - 12) != cb (L - 12) ∨ x (L - 11) != cb (L - 11)`, then `x (L - 12) = !cb (L - 12)` and `Lock x (L - 12)`;
2. At `k = 2` (`8` cells), `twoStepNonLock` satisfies `forall i < 0, evol twoStepNonLock 2 i = cb i`
   and `twoStepNonLock (-8) = !cb (-8)`, yet `¬ Lock twoStepNonLock (-8)`. -/
theorem three_step_max_shift_forces_lock_and_two_step_counterexample :
    (forall (x : Int -> Bool) (L : Int), L % 2 = 0 ->
      (forall i : Int, i < L -> evol x 3 i = cb i) ->
      (x (L - 12) ≠ cb (L - 12) ∨ x (L - 11) ≠ cb (L - 11)) ->
      x (L - 12) = !cb (L - 12) ∧ Lock x (L - 12)) ∧
    ((forall i : Int, i < 0 -> evol twoStepNonLock 2 i = cb i) ∧
      twoStepNonLock (-8) = !cb (-8) ∧ ¬ Lock twoStepNonLock (-8)) := by
  refine ⟨?_, ?_⟩
  · intro x L hL hcl hfr
    let xs : Int -> Bool := fun q => x (L + q)
    have hcl_s : forall i : Int, i < 0 -> evol xs 3 i = cb i := fun i hi => by
      rw [evol_shift_int L x 3 i, hcl (L + i) (by omega), cb_even_add L hL i]
    have hfr_s : xs (-12) ≠ cb (-12) ∨ xs (-11) ≠ cb (-11) := by
      have e12 : L + -12 = L - 12 := by omega
      have e11 : L + -11 = L - 11 := by omega
      simp only [xs, e12, e11, ← cb_even_add L hL (-12), ← cb_even_add L hL (-11)]
      exact hfr
    obtain ⟨hx12, a, _, ha_cl, ha_wd⟩ := three_step_lock_zero xs hcl_s hfr_s
    have e12 : L + -12 = L - 12 := by omega
    refine ⟨?_, a, by omega, fun i hi => ?_, fun k hk => ?_⟩
    · simp only [xs, e12] at hx12; rw [hx12, ← cb_even_add L hL (-12), e12]
    · have hq := ha_cl (i - L) (by omega)
      have es : L + (i - L) = i := by omega
      simp only [xs, es] at hq; rw [hq, ← cb_even_add L hL (i - L), es]
    · have hw := ha_wd k hk
      have ek : L + (-12 + (k : Int)) = L - 12 + (k : Int) := by omega
      simp only [xs, ek] at hw
      rw [hw, ← cb_even_add L hL (-12 + (k : Int)), ek]
  · refine ⟨?_, by decide, ?_⟩
    · intro i hi
      by_cases hi10 : i < -10
      · refine (evol_cone_eq 2 twoStepNonLock cb i (fun q h1 h2 => ?_)).trans (evol_cb 2 i)
        unfold twoStepNonLock
        have hno : ¬(-8 ≤ q ∧ q ≤ 1) := by omega
        simp [hno]
      · have hk_lt : (i + 10).toNat < 10 := by omega
        have hi_eq : i = -10 + ((i + 10).toNat : Int) := by omega
        rw [hi_eq]
        have h10 : (List.range 10).all (fun k =>
            evol twoStepNonLock 2 (-10 + (k : Int)) == cb (-10 + (k : Int))) = true := by
          simp only [evol_succ_cd, evol_zero_cd]
          decide
        have hm := List.all_eq_true.mp h10 (i + 10).toNat (List.mem_range.mpr hk_lt)
        exact beq_iff_eq.mp hm
    · rintro ⟨a, _, _, hwd⟩
      have h9 := hwd 9 (by decide)
      have hev : twoStepNonLock (-8 + ((9 : Nat) : Int)) = true := by decide
      have hrhs : xor (cb (-8 + ((9 : Nat) : Int))) (letter a 9) = false := by cases a <;> decide
      rw [hev, hrhs] at h9; exact Bool.noConfusion h9

/-! ### 2. All-`t >= 3` maximal-speed orbit locking on `Int` and `Rule30ZeroBoundary.zrow` -/

/-- **All-`t >= 3` Maximal-Speed Orbit Locking (`max_speed_orbit_forces_lock_all_t`):**
for **every** `x : Int -> Bool`, **every** `t >= 3`, and **every** even `L : Int`, if
`forall i < L, evol x t i = cb i` and `x (L - 4*t) != cb (L - 4*t) ∨ x (L - 4*t + 1) != cb (L - 4*t + 1)`,
then `x (L - 4*t) = !cb (L - 4*t)`, `Lock x (L - 4*t)`, and `Lock (evol x s) (L - 4*(t - s))` for every `s + 3 <= t`. -/
theorem max_speed_orbit_forces_lock_all_t (x : Int -> Bool) (t : Nat) (ht : 3 ≤ t) (L : Int) (hL : L % 2 = 0)
    (hcl : forall i : Int, i < L -> evol x t i = cb i)
    (hfr : x (L - 4 * (t : Int)) ≠ cb (L - 4 * (t : Int)) ∨
           x (L - 4 * (t : Int) + 1) ≠ cb (L - 4 * (t : Int) + 1)) :
    x (L - 4 * (t : Int)) = !cb (L - 4 * (t : Int)) ∧
    Lock x (L - 4 * (t : Int)) ∧
    (forall s : Nat, s + 3 ≤ t -> Lock (evol x s) (L - 4 * ((t - s : Nat) : Int))) := by
  have evol_clean_run : forall (u : Nat) (B : Int),
      (forall i : Int, i < B -> evol x u i = cb i) -> (forall i : Int, i < B - 4 * (u : Int) -> x i = cb i) := by
    intro u; induction u with
    | zero => intro B hB i hi; simpa [evol_zero_cd] using hB i (by omega)
    | succ u ih =>
        intro B hB i hi
        have hpre := pre_clean_left (evol x u) (evol x (u + 1)) B ((preAll_evol x u).pre (B - 1)) hB
        exact ih (B - 4) hpre i (by omega)
  have hlock_tm3 : Lock (evol x (t - 3)) (L - 12) := by
    have ht_sp : (t - 3) + 3 = t := by omega
    have hcl3 : forall i : Int, i < L -> evol (evol x (t - 3)) 3 i = cb i := fun i hi => by
      rw [evol_add_cd (t - 3) 3 x i, ht_sp]; exact hcl i hi
    have hfr3 : evol x (t - 3) (L - 12) ≠ cb (L - 12) ∨ evol x (t - 3) (L - 11) ≠ cb (L - 11) := by
      refine Classical.byContradiction fun hnot => ?_
      have hc12 : evol x (t - 3) (L - 12) = cb (L - 12) := by
        cases h : evol x (t - 3) (L - 12) == cb (L - 12)
        · exfalso; exact hnot (Or.inl (beq_eq_false_iff_ne.mp h))
        · exact beq_iff_eq.mp h
      have hc11 : evol x (t - 3) (L - 11) = cb (L - 11) := by
        cases h : evol x (t - 3) (L - 11) == cb (L - 11)
        · exfalso; exact hnot (Or.inr (beq_eq_false_iff_ne.mp h))
        · exact beq_iff_eq.mp h
      have e_t1 : t = t - 1 + 1 := by omega
      have e_t2 : t - 1 = t - 2 + 1 := by omega
      have e_t3 : t - 2 = t - 3 + 1 := by omega
      have h2 : forall i : Int, i < L - 4 -> evol x (t - 1) i = cb i := fun i hi =>
        pre_clean_left (evol x (t - 1)) (evol x t) L (by rw [e_t1]; exact (preAll_evol x (t - 1)).pre (L - 1)) hcl i hi
      have h1 : forall i : Int, i < L - 8 -> evol x (t - 2) i = cb i := fun i hi =>
        pre_clean_left (evol x (t - 2)) (evol x (t - 1)) (L - 4) (by rw [e_t2]; exact (preAll_evol x (t - 2)).pre (L - 4 - 1)) h2 i (by omega)
      have hcl_below12 : forall i : Int, i < L - 12 -> evol x (t - 3) i = cb i := fun i hi =>
        pre_clean_left (evol x (t - 3)) (evol x (t - 2)) (L - 8) (by rw [e_t3]; exact (preAll_evol x (t - 3)).pre (L - 8 - 1)) h1 i (by omega)
      have hcl_below10 : forall i : Int, i < L - 10 -> evol x (t - 3) i = cb i := fun i hi => by
        by_cases hlt : i < L - 12
        · exact hcl_below12 i hlt
        · have hc : i = L - 12 ∨ i = L - 11 := by omega
          rcases hc with rfl | rfl; exact hc12; exact hc11
      have hx_cl := evol_clean_run (t - 3) (L - 10) hcl_below10
      rcases hfr with h0 | h1
      · exact h0 (hx_cl (L - 4 * (t : Int)) (by omega))
      · exact h1 (hx_cl (L - 4 * (t : Int) + 1) (by omega))
    exact (three_step_max_shift_forces_lock_and_two_step_counterexample.1 (evol x (t - 3)) L hL hcl3 hfr3).2
  have hlock_s : forall s : Nat, s + 3 ≤ t -> Lock (evol x s) (L - 4 * ((t - s : Nat) : Int)) := by
    intro s hs
    have hd : t - 3 = s + (t - 3 - s) := by omega
    rw [hd] at hlock_tm3
    have hev : evol x (s + (t - 3 - s)) = evol (evol x s) (t - 3 - s) := by
      funext q; exact (evol_add_cd s (t - 3 - s) x q).symm
    rw [hev] at hlock_tm3
    have hr := lock_run (evol x s) (t - 3 - s) (L - 12) hlock_tm3
    have el : L - 12 - 4 * ((t - 3 - s : Nat) : Int) = L - 4 * ((t - s : Nat) : Int) := by omega
    rw [el] at hr; exact hr
  have hlock0 : Lock x (L - 4 * (t : Int)) := by
    have h0 := hlock_s 0 (by omega)
    have ez : evol x 0 = x := funext (evol_zero_cd x)
    have et : ((t - 0 : Nat) : Int) = (t : Int) := by omega
    rw [ez, et] at h0; exact h0
  exact ⟨(lock_front hlock0).2, hlock0, hlock_s⟩

private theorem zrow_semiflow_cd : forall (s d : Nat) (z : Nat -> Bool) (k : Nat),
    zrow (zrow z s) d k = zrow z (s + d) k
  | s, 0, z, 0 => by simp [zrow_wall]
  | s, 0, z, k + 1 => by rw [zrow_zero]; rfl
  | s, d + 1, z, 0 => by simp [zrow_wall]
  | s, d + 1, z, k + 1 => by
      have hs : s + (d + 1) = (s + d) + 1 := by omega
      rw [zrow_succ, zrow_semiflow_cd s d z (k + 2), zrow_semiflow_cd s d z (k + 1),
          zrow_semiflow_cd s d z k, hs, zrow_succ]

private theorem onLine_zrow_eq_evol : forall (s : Nat) (z : Nat -> Bool) (i : Int),
    (s = 0 ∨ i ≤ -(s : Int)) -> onLine (zrow z s) i = evol (onLine (zrow z 0)) s i
  | 0, z, i, _ => (evol_zero_cd (onLine (zrow z 0)) i).symm
  | s + 1, z, i, hcond => by
      have hi : i ≤ -((s + 1 : Nat) : Int) := by rcases hcond with h0 | hle; omega; exact hle
      have hp := pre_zrow z s i (by omega)
      have hsub : forall q : Int, q ≤ i + 1 -> (s = 0 ∨ q ≤ -(s : Int)) := fun q hq => by
        by_cases hs0 : s = 0
        · exact Or.inl hs0
        · exact Or.inr (by omega)
      rw [hp, evol_succ_cd,
          onLine_zrow_eq_evol s z (i - 1) (hsub (i - 1) (by omega)),
          onLine_zrow_eq_evol s z i (hsub i (by omega)),
          onLine_zrow_eq_evol s z (i + 1) (hsub (i + 1) (by omega))]

/-- **Zero-Boundary `zrow` Maximal-Speed Converse (`zbl_max_speed_forces_zlock_all_t`):**
for **every** `y : Nat -> Bool`, **every** `t >= 3`, and **every** positive even `m >= 2`, if
`forall k > m, zrow y t k = stripe k` and `y (m + 4*t) != stripe (m + 4*t) ∨ y (m + 4*t - 1) != stripe (m + 4*t - 1)`,
then `y (m + 4*t) = !stripe (m + 4*t)` and `ZLock y (m + 4*t)`. -/
theorem zbl_max_speed_forces_zlock_all_t (y : Nat -> Bool) (t : Nat) (ht : 3 ≤ t)
    (m : Nat) (hm2 : 2 ≤ m) (hmev : m % 2 = 0)
    (hstr : forall k : Nat, m < k -> zrow y t k = stripe k)
    (hfr : y (m + 4 * t) ≠ stripe (m + 4 * t) ∨ y (m + 4 * t - 1) ≠ stripe (m + 4 * t - 1)) :
    y (m + 4 * t) = !stripe (m + 4 * t) ∧ ZLock y (m + 4 * t) := by
  have zbl_step_clean : forall (s d : Nat), (forall k : Nat, d < k -> zrow y (s + 1) k = stripe k) ->
      (forall k : Nat, d + 4 < k -> zrow y s k = stripe k) := by
    intro s d hd k hk
    have hp := pre_clean_left (onLine (zrow y s)) (onLine (zrow y (s + 1))) (-(d : Int))
      (fun i hi => pre_zrow y s i (by omega))
      (fun i hi => by
        obtain ⟨u, rfl⟩ : exists u : Nat, i = -(u : Int) := ⟨(-i).toNat, by omega⟩
        rw [onLine_neg _ (zrow_wall y (s + 1)) u, cb_neg]; exact hd u (by omega))
      (-(k : Int)) (by omega)
    rw [onLine_neg _ (zrow_wall y s) k, cb_neg] at hp; exact hp
  have zbl_clean_run : forall (u d : Nat), (forall k : Nat, d < k -> zrow y u k = stripe k) ->
      (forall k : Nat, d + 4 * u < k -> zrow y 0 k = stripe k) := by
    intro u; induction u with
    | zero => intro d hd k hk; exact hd k (by omega)
    | succ u ih => intro d hd k hk; exact ih (d + 4) (zbl_step_clean u d hd) k (by omega)
  have hfr3 : zrow y (t - 3) (m + 12) ≠ stripe (m + 12) ∨ zrow y (t - 3) (m + 11) ≠ stripe (m + 11) := by
    refine Classical.byContradiction fun hnot => ?_
    have hc12 : zrow y (t - 3) (m + 12) = stripe (m + 12) := by
      cases h : zrow y (t - 3) (m + 12) == stripe (m + 12)
      · exfalso; exact hnot (Or.inl (beq_eq_false_iff_ne.mp h))
      · exact beq_iff_eq.mp h
    have hc11 : zrow y (t - 3) (m + 11) = stripe (m + 11) := by
      cases h : zrow y (t - 3) (m + 11) == stripe (m + 11)
      · exfalso; exact hnot (Or.inr (beq_eq_false_iff_ne.mp h))
      · exact beq_iff_eq.mp h
    have e_t1 : t - 1 + 1 = t := by omega
    have e_t2 : t - 2 + 1 = t - 1 := by omega
    have e_t3 : t - 3 + 1 = t - 2 := by omega
    have hs1 := zbl_step_clean (t - 1) m (fun k hk => by rw [e_t1]; exact hstr k hk)
    have hs2 := zbl_step_clean (t - 2) (m + 4) (fun k hk => by rw [e_t2]; exact hs1 k hk)
    have hs3 := zbl_step_clean (t - 3) (m + 8) (fun k hk => by rw [e_t3]; exact hs2 k hk)
    have hs10 : forall k : Nat, m + 10 < k -> zrow y (t - 3) k = stripe k := fun k hk => by
      by_cases hgt : m + 12 < k
      · exact hs3 k hgt
      · have hc : k = m + 12 ∨ k = m + 11 := by omega
        rcases hc with rfl | rfl; exact hc12; exact hc11
    have hz0 := zbl_clean_run (t - 3) (m + 10) hs10
    rcases hfr with h0 | h1
    · have hz := hz0 (m + 4 * t) (by omega)
      have he : m + 4 * t = (m + 4 * t - 1) + 1 := by omega
      rw [he, zrow_zero, ← he] at hz; exact h0 hz
    · have hz := hz0 (m + 4 * t - 1) (by omega)
      have he : m + 4 * t - 1 = (m + 4 * t - 2) + 1 := by omega
      rw [he, zrow_zero, ← he] at hz; exact h1 hz
  have hz0_id : zrow (zrow y (t - 3)) 0 = zrow y (t - 3) := by
    funext k; cases k with | zero => simp [zrow_wall] | succ j => rw [zrow_zero]
  let x3 := onLine (zrow y (t - 3))
  have hcl_x3 : forall i : Int, i < -(m : Int) -> evol x3 3 i = cb i := fun i hi => by
    have hev := onLine_zrow_eq_evol 3 (zrow y (t - 3)) i (Or.inr (by omega))
    rw [hz0_id] at hev
    have hsemi : zrow (zrow y (t - 3)) 3 = zrow y t := by
      funext k; rw [zrow_semiflow_cd]; exact congrArg (fun u => zrow y u k) (by omega)
    rw [hsemi] at hev
    rw [← hev]
    obtain ⟨u, rfl⟩ : exists u : Nat, i = -(u : Int) := ⟨(-i).toNat, by omega⟩
    rw [onLine_neg _ (zrow_wall y t) u, cb_neg]; exact hstr u (by omega)
  have hfr_x3 : x3 (-(m : Int) - 12) ≠ cb (-(m : Int) - 12) ∨
                x3 (-(m : Int) - 11) ≠ cb (-(m : Int) - 11) := by
    have e12 : -(m : Int) - 12 = -((m + 12 : Nat) : Int) := by omega
    have e11 : -(m : Int) - 11 = -((m + 11 : Nat) : Int) := by omega
    rw [e12, e11]
    simp only [x3, onLine_neg _ (zrow_wall y (t - 3)), cb_neg]
    exact hfr3
  have hlock_x3 := (three_step_max_shift_forces_lock_and_two_step_counterexample.1 x3 (-(m : Int))
    (by omega) hcl_x3 hfr_x3).2
  obtain ⟨a, ha_x3⟩ := hlock_x3
  have e12 : -(m : Int) - 12 = -((m + 12 : Nat) : Int) := by omega
  rw [e12] at ha_x3
  have hzlock_tm3 : ZLock (zrow y (t - 3)) (m + 12) :=
    ⟨a, (zlockAt_iff a (zrow y (t - 3)) (zrow_wall y (t - 3)) (m + 12) (by omega)).mpr ha_x3⟩
  have hzlock0 := zbl_lock_run y (t - 3) (m + 12) (by omega) hzlock_tm3
  have emt : m + 12 + 4 * (t - 3) = m + 4 * t := by omega
  rw [emt] at hzlock0
  obtain ⟨b, hb_ev, hb_cl, hb_wd⟩ := hzlock0
  have hzl_y : ZLock y (m + 4 * t) := by
    refine ⟨b, hb_ev, fun k hk => ?_, fun k hk => ?_⟩
    · have hz := hb_cl k hk
      have he : k = (k - 1) + 1 := by omega
      rw [he, zrow_zero, ← he] at hz; exact hz
    · have hw := hb_wd k hk
      have he : m + 4 * t - k = (m + 4 * t - k - 1) + 1 := by omega
      rw [he, zrow_zero, ← he] at hw; exact hw
  rcases hzl_y with ⟨b2, hzl_b2⟩
  have h0_wd := hzl_b2.2.2 0 (by decide)
  have hl0 : letter b2 0 = true := rfl
  simp only [Nat.sub_zero, hl0] at h0_wd
  have hnot_s : xor (stripe (m + 4 * t)) true = !stripe (m + 4 * t) := by
    cases stripe (m + 4 * t) <;> rfl
  rw [hnot_s] at h0_wd
  exact ⟨h0_wd, ⟨b2, hzl_b2⟩⟩

/-! ### 3. Exact unit velocity of the rightmost checkerboard defect & uniqueness of periodic `FinPert` -/

/-- **Rightmost Checkerboard Defect Exact Velocity (`right_defect_exact_velocity_backward_and_forward`):**
1. Backward (`PreAll`): if `y R != cb R` and `forall i > R, y i = cb i`, then every global predecessor
   `x` (`PreAll x y`) satisfies `x (R - 1) != cb (R - 1)` and `forall i > R - 1, x i = cb i`;
2. Forward (`evol`): if `x R != cb R` and `forall i > R, x i = cb i`, then for **every** `t : Nat`,
   `evol x t (R + t) != cb (R + t)` and `forall i > R + t, evol x t i = cb i`. -/
theorem right_defect_exact_velocity_backward_and_forward :
    (forall (x y : Int -> Bool) (R : Int), PreAll x y ->
      y R ≠ cb R -> (forall i : Int, R < i -> y i = cb i) ->
      x (R - 1) ≠ cb (R - 1) ∧ (forall i : Int, R - 1 < i -> x i = cb i)) ∧
    (forall (x : Int -> Bool) (R : Int),
      x R ≠ cb R -> (forall i : Int, R < i -> x i = cb i) ->
      forall t : Nat, evol x t (R + (t : Int)) ≠ cb (R + (t : Int)) ∧
        (forall i : Int, R + (t : Int) < i -> evol x t i = cb i)) := by
  refine ⟨?_, ?_⟩
  · intro x y R hpre hyR hyhi
    have hxge := pre_clean_right x y R hpre hyhi
    refine ⟨fun heq => hyR ?_, fun i hi => hxge i (by omega)⟩
    rw [hpre R, heq, hxge R (by omega), hxge (R + 1) (by omega), cb_fixed R]
  · intro x R hxR hxhi t
    induction t with
    | zero =>
        have e0 : R + ((0 : Nat) : Int) = R := by omega
        rw [e0]; simp only [evol_zero_cd]; exact ⟨hxR, hxhi⟩
    | succ t ih =>
        obtain ⟨htop, hclean⟩ := ih
        refine ⟨fun heq => htop ?_, fun i hi => ?_⟩
        · have hstep : evol x (t + 1) (R + ((t + 1 : Nat) : Int)) =
              xor (evol x t (R + (t : Int)))
                  (cb (R + ((t + 1 : Nat) : Int)) || cb (R + ((t + 1 : Nat) : Int) + 1)) := by
            rw [evol_succ_cd, rule_eq_xor_or_cd,
                show R + ((t + 1 : Nat) : Int) - 1 = R + (t : Int) by omega,
                hclean (R + ((t + 1 : Nat) : Int)) (by omega),
                hclean (R + ((t + 1 : Nat) : Int) + 1) (by omega)]
          have hcb : cb (R + ((t + 1 : Nat) : Int)) =
              xor (cb (R + (t : Int)))
                  (cb (R + ((t + 1 : Nat) : Int)) || cb (R + ((t + 1 : Nat) : Int) + 1)) := by
            have hf := (cb_fixed (R + ((t + 1 : Nat) : Int))).symm
            rw [rule_eq_xor_or_cd, show R + ((t + 1 : Nat) : Int) - 1 = R + (t : Int) by omega] at hf
            exact hf
          rw [heq] at hstep
          have hcomb := hstep.symm.trans hcb
          generalize evol x t (R + (t : Int)) = a at hcomb
          generalize cb (R + (t : Int)) = b at hcomb
          generalize (cb (R + ((t + 1 : Nat) : Int)) || cb (R + ((t + 1 : Nat) : Int) + 1)) = c at hcomb
          revert hcomb; cases a <;> cases b <;> cases c <;> simp
        · rw [evol_succ_cd, hclean (i - 1) (by omega), hclean i (by omega),
              hclean (i + 1) (by omega), cb_fixed i]

private theorem exists_max_defect_cd : forall (N : Nat) (x : Int -> Bool) (i0 : Int),
    x i0 ≠ cb i0 -> (forall i : Int, i0 + (N : Int) < i -> x i = cb i) ->
    exists R : Int, x R ≠ cb R ∧ (forall i : Int, R < i -> x i = cb i)
  | 0, x, i0, hi0, hhi => ⟨i0, hi0, fun i hi => hhi i (by omega)⟩
  | N + 1, x, i0, hi0, hhi => by
      by_cases htop : x (i0 + ((N + 1 : Nat) : Int)) = cb (i0 + ((N + 1 : Nat) : Int))
      · refine exists_max_defect_cd N x i0 hi0 (fun i hi => ?_)
        by_cases heq : i = i0 + ((N + 1 : Nat) : Int)
        · subst heq; exact htop
        · exact hhi i (by omega)
      · exact ⟨i0 + ((N + 1 : Nat) : Int), htop, hhi⟩

/-- **Strict Orbit Injectivity and Uniqueness of `cb` Among Periodic `FinPert` Rows (`finPert_unique_periodic_and_aperiodic_orbits`):**
1. Every `FinPert x` with `x != cb` has a unique rightmost defect `R` and a strictly injective
   forward orbit (`forall t1 t2, t1 != t2 -> evol x t1 != evol x t2`);
2. For every `FinPert x`, the orbit `t |-> evol x t` is eventually periodic **if and only if** `x = cb`. -/
theorem finPert_unique_periodic_and_aperiodic_orbits :
    (forall x : Int -> Bool, FinPert x -> x ≠ cb ->
      (exists R : Int, x R ≠ cb R ∧ (forall i : Int, R < i -> x i = cb i)) ∧
      (forall t1 t2 : Nat, t1 ≠ t2 -> evol x t1 ≠ evol x t2)) ∧
    (forall x : Int -> Bool, FinPert x ->
      ((exists T P : Nat, 1 ≤ P ∧ forall t : Nat, T ≤ t -> evol x (t + P) = evol x t) ↔ x = cb)) := by
  have hmain : forall x : Int -> Bool, FinPert x -> x ≠ cb ->
      (exists R : Int, x R ≠ cb R ∧ (forall i : Int, R < i -> x i = cb i)) ∧
      (forall t1 t2 : Nat, t1 ≠ t2 -> evol x t1 ≠ evol x t2) := by
    intro x ⟨A, B, hAB⟩ hne
    have hex_diff : exists i0 : Int, x i0 ≠ cb i0 := by
      refine Classical.byContradiction fun hall => hne (funext fun i => ?_)
      cases h : x i == cb i
      · exfalso; exact hall ⟨i, beq_eq_false_iff_ne.mp h⟩
      · exact beq_iff_eq.mp h
    obtain ⟨i0, hi0⟩ := hex_diff
    have hi0B : i0 ≤ B := by
      refine Classical.byContradiction fun hgt => hi0 (hAB i0 (Or.inr (by omega)))
    obtain ⟨R, hR1, hR2⟩ := exists_max_defect_cd (B - i0).toNat x i0 hi0
      (fun i hi => hAB i (Or.inr (by omega)))
    refine ⟨⟨R, hR1, hR2⟩, fun t1 t2 hne_t heq_ev => ?_⟩
    have hvel := right_defect_exact_velocity_backward_and_forward.2 x R hR1 hR2
    by_cases hlt : t1 < t2
    · have hc1 := (hvel t1).2 (R + (t2 : Int)) (by omega)
      have hc2 := (hvel t2).1
      rw [← heq_ev] at hc2; exact hc2 hc1
    · have hgt : t2 < t1 := by omega
      have hc2 := (hvel t2).2 (R + (t1 : Int)) (by omega)
      have hc1 := (hvel t1).1
      rw [heq_ev] at hc1; exact hc1 hc2
  refine ⟨hmain, fun x hfp => ⟨?_, fun hxcb => ?_⟩⟩
  · rintro ⟨T, P, hP1, hper⟩
    refine Classical.byContradiction fun hne => ?_
    exact (hmain x hfp hne).2 (T + P) T (by omega) (hper T (Nat.le_refl T))
  · subst hxcb; refine ⟨0, 1, Nat.le_refl 1, fun t _ => ?_⟩
    funext i; rw [evol_cb, evol_cb]

end Ruliology.CellularAutomata.Rule30CheckerboardDynamics
