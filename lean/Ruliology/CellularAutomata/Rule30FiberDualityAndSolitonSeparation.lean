module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30LinearCharts
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30QuadraticLeftPermutive

/-!
# Rule 30 fiber duality, exact strip atoms, Rule 180 separation, and escaping eastern solitons

This module establishes four structural results on spacetime strip fibers and eastern
perturbations of Rule 30 (`Rule30Jen.rule`, `Rule30Realization.evol`, `Rule30Realization.rh`),
contrasting Rule 30 with the nonlinear left-permutive sister Rule 180
(`Rule30QuadraticLeftPermutive.rule180`):

1. `left_permutive_strip_fiber_duality_and_rule30_topbit_symmetry`: connects the one-sided
   light-speed map `Nat.repeat (lpStep g30)` directly to `Rule30Realization.evol`; proves that for
   all 16 left-permutive elementary rules `l ⊕ g(c, r)`, all widths `w ≥ 2`, and all heights
   `t ≥ 2`, every realized rest-frame `(w × t strip, right column)` fiber has one quarter of the
   lifted `w × (t - 1)` parent count and every realized light-speed `(w × t strip, right column)`
   fiber has one half of its lifted parent count (where the light-speed parent also fixes the
   length-`(w - 1)` prefix `topPrefixT` at time `t - 1`); and proves an involutive conditional
   fiber equality on height-`(t - 1)` width-2 Rule 30 rest strips under `toggleW2` and the eastern
   bit `Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 3`. This complements horizontal-row lightcone
   retrodiction in `Rule30EntropicBorders` and `Rule30Emulation` by establishing vertical
   spacetime-strip fiber identities across all widths.
2. `impenetrable_alternating_wall_and_rule30_exact_max_atom`: proves directly on
   `Rule30Realization.evol` that the alternating half-line wall `altWallAt w z` is invariant to
   arbitrary eastern tails `z : Nat → Bool` at all times `t` on `i ≤ w - 1`, so any two eastern
   tails realize the same `w × t` strip under `evol` and `stripF g30` for every `w ≥ 1, t ≥ 1`,
   while left-permutivity (`Rule30LightCone.evol_flip_leftmost`) forces every `w × t` strip to have
   at most one left/base completion `[-(t - 1), w - 1]` per eastern tail `[w, w + t - 2]`.
3. `rule30_vs_rule180_strip_collapse_and_exact_counts`: proves that the 3-step light-speed
   two-preimage strip descent `Ystrip (lpStep g30) 3` is empty for Rule 30 (via absence of
   isolated ones at depth 1 and zero-tail collapse at depth 2), in sharp contrast with Rule 180
   (whose lone-seed orbit is analyzed in `Rule30Rule180LoneSeed` and `Rule30QuadraticLeftPermutive`):
   for Rule 180, the `(2 * t - 1)`-bit light-speed preimage count `cnt0_180 t` of `0 ^ t` satisfies
   `6 * cnt0_180 t = 4 ^ t + 2` and `3 * cnt0_180 t = 2 ^ (2 * t - 1) + 1` for all `t ≥ 1`, and the
   eastern rest-frame branching language satisfies `inBranch180 m u ↔ inProd180 m u` for all
   `m ≥ 1`. Separately, the numerical recurrence `cardL180` satisfies
   `cardL180 m = (m + 2) * 2 ^ (m - 1)` for `m ≥ 1` and `4 * cardL180 (t - 1) = (t + 1) * 2 ^ t`
   for `t ≥ 1`.
4. `escaping_soliton_on_driven_east_never_reaches_column_one`: proves directly on
   `Rule30Realization.rh`, `Rule30Realization.conf`, `Rule30Realization.evol`, and
   `Rule30CurtisHedlundShift.flipSite` that for every driving column `c : Nat → Bool`, the
   single-bit eastern perturbation between `solitonE` (`010^∞` on `p ≥ 1`) and `flipSite 3 solitonE`
   (`0110^∞` on `p ≥ 1`) satisfies `SolitonInv k` at every even time `2 * k` on `rh` (so its sole
   discrepancy sits at site `2 * k + 3` at time `2 * k`), leaves column `1` of `rh` unchanged at
   every time `t : Nat`, and yields two bi-infinite Rule 30 configurations `conf solitonE c` and
   `conf (flipSite 3 solitonE) c` differing solely at site `3` whose `evol` histories agree on the
   entire half-space `p ≤ 1` for all `t : Nat`.

These results concern arbitrary bi-infinite configurations and driven half-spaces; Rule 30 Prize
Problems 1, 2, and 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FiberDualityAndSolitonSeparation

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (g30 evol rh lc ycol conf evol_conf xor_xor_cancel)
open Ruliology.CellularAutomata.Rule30LightCone (evol_flip_leftmost)
open Ruliology.CellularAutomata.Rule30LinearCharts (shn flipAt flipAt_ne flipAt_self)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (flipSite)
open Ruliology.CellularAutomata.Rule30QuadraticLeftPermutive (rule180)

set_option autoImplicit false

/-! ## Section 1: Left-Permutive Light-Speed Dynamics and Finite-Configuration Counting -/

/-- General left-permutive elementary step in the light-speed frame:
`lpStep g x j = xor (x j) (g (x (j + 1)) (x (j + 2)))`. -/
def lpStep (g : Bool → Bool → Bool) (x : Nat → Bool) : Nat → Bool :=
  fun j => xor (x j) (g (x (j + 1)) (x (j + 2)))

/-- Right-pair Boolean function for Rule 180 (`Rule30QuadraticLeftPermutive.rule180`). -/
def rule180Right (c r : Bool) : Bool := c && !r

/-- Extend a finite bit-vector `Fin N → Bool` by `false` to `Nat → Bool`. -/
def extendCfg {N : Nat} (f : Fin N → Bool) : Nat → Bool :=
  fun j => if h : j < N then f ⟨j, h⟩ else false

/-- Prepend a single bit `b` to `f : Fin N → Bool`. -/
def consCfg {N : Nat} (b : Bool) (f : Fin N → Bool) : Fin (N + 1) → Bool :=
  fun i =>
    match i with
    | ⟨0, _⟩ => b
    | ⟨j + 1, h⟩ => f ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Drop coordinate `0` of `f : Fin (N + 1) → Bool`. -/
def tailCfg {N : Nat} (f : Fin (N + 1) → Bool) : Fin N → Bool :=
  fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Exact count of `f : Fin N → Bool` satisfying a Boolean predicate `P`. -/
def countCfg : (N : Nat) → ((Fin N → Bool) → Bool) → Nat
  | 0, P => if P (fun i => Fin.elim0 i) then 1 else 0
  | N + 1, P =>
    countCfg N (fun f => P (consCfg false f)) + countCfg N (fun f => P (consCfg true f))

private def encodeCfg : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => (if f ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + 2 * encodeCfg k (tailCfg f)

private def decodeCfg : (k : Nat) → Nat → (Fin k → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, n => consCfg (n % 2 == 1) (decodeCfg k (n / 2))

private theorem lpStep_shn (g : Bool → Bool → Bool) (k : Nat) (x : Nat → Bool) :
    lpStep g (shn k x) = shn k (lpStep g x) := by
  funext j
  simp [lpStep, shn, Nat.add_assoc]

private theorem lpIter_shn (g : Bool → Bool → Bool) (s k : Nat) (x : Nat → Bool) :
    Nat.repeat (lpStep g) s (shn k x) = shn k (Nat.repeat (lpStep g) s x) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp [Nat.repeat, ih, lpStep_shn]

private theorem lpIter_step_comm (g : Bool → Bool → Bool) (s : Nat) (x : Nat → Bool) :
    Nat.repeat (lpStep g) s (lpStep g x) = Nat.repeat (lpStep g) (s + 1) x := by
  induction s with
  | zero => rfl
  | succ s ih => simp [Nat.repeat, ih]

private theorem lpIter_congr_cone (g : Bool → Bool → Bool) (s : Nat) (x y : Nat → Bool) (j : Nat)
    (h : ∀ i, j ≤ i → i ≤ j + 2 * s → x i = y i) :
    Nat.repeat (lpStep g) s x j = Nat.repeat (lpStep g) s y j := by
  induction s generalizing j with
  | zero =>
    exact h j (Nat.le_refl j) (by omega)
  | succ s ih =>
    simp only [Nat.repeat, lpStep]
    have h0 := ih j (fun i hi1 hi2 => h i hi1 (by omega))
    have h1 := ih (j + 1) (fun i hi1 hi2 => h i (by omega) (by omega))
    have h2 := ih (j + 2) (fun i hi1 hi2 => h i (by omega) (by omega))
    rw [h0, h1, h2]

private theorem lpIter_flipAt_left (g : Bool → Bool → Bool) (s j : Nat) (x : Nat → Bool) :
    Nat.repeat (lpStep g) s (flipAt x j) j = !(Nat.repeat (lpStep g) s x j) := by
  induction s with
  | zero => exact flipAt_self x j
  | succ s ih =>
    simp only [Nat.repeat, lpStep]
    have h1 : Nat.repeat (lpStep g) s (flipAt x j) (j + 1) = Nat.repeat (lpStep g) s x (j + 1) := by
      apply lpIter_congr_cone
      intro i hi1 _
      exact flipAt_ne (by omega)
    have h2 : Nat.repeat (lpStep g) s (flipAt x j) (j + 2) = Nat.repeat (lpStep g) s x (j + 2) := by
      apply lpIter_congr_cone
      intro i hi1 _
      exact flipAt_ne (by omega)
    rw [ih, h1, h2]
    cases Nat.repeat (lpStep g) s x j <;> cases g (Nat.repeat (lpStep g) s x (j + 1)) (Nat.repeat (lpStep g) s x (j + 2)) <;> rfl

private theorem lpIter_rule30_eq_evol (s : Nat) (x : Int → Bool) (base : Int) (j : Nat) :
    Nat.repeat (lpStep g30) s (fun k => x (base + (k : Int))) j =
    evol x s (base + (j : Int) + (s : Int)) := by
  induction s generalizing j with
  | zero =>
    simp [Nat.repeat, evol]
  | succ s ih =>
    simp only [Nat.repeat, lpStep, g30]
    rw [ih j, ih (j + 1), ih (j + 2)]
    change rule (evol x s (base + (j : Int) + (s : Int)))
                (evol x s (base + ((j + 1 : Nat) : Int) + (s : Int)))
                (evol x s (base + ((j + 2 : Nat) : Int) + (s : Int))) =
           rule (evol x s (base + (j : Int) + ((s + 1 : Nat) : Int) - 1))
                (evol x s (base + (j : Int) + ((s + 1 : Nat) : Int)))
                (evol x s (base + (j : Int) + ((s + 1 : Nat) : Int) + 1))
    congr 2 <;> omega

private theorem extendCfg_cons_zero {N : Nat} (b : Bool) (f : Fin N → Bool) :
    extendCfg (consCfg b f) 0 = b := by
  simp [extendCfg, consCfg]

private theorem extendCfg_cons_succ {N : Nat} (b : Bool) (f : Fin N → Bool) (j : Nat) :
    extendCfg (consCfg b f) (j + 1) = extendCfg f j := by
  by_cases h : j < N
  · have h' : j + 1 < N + 1 := Nat.succ_lt_succ h
    simp [extendCfg, consCfg, h, h']
  · have h' : ¬ (j + 1 < N + 1) := by omega
    simp [extendCfg, h, h']

private theorem shn_one_extendCfg_cons {N : Nat} (b : Bool) (f : Fin N → Bool) :
    shn 1 (extendCfg (consCfg b f)) = extendCfg f := by
  funext j
  simpa [shn, Nat.add_comm] using extendCfg_cons_succ b f j

private theorem shn_two_extendCfg_cons {N : Nat} (b0 b1 : Bool) (f : Fin N → Bool) :
    shn 2 (extendCfg (consCfg b0 (consCfg b1 f))) = extendCfg f := by
  funext j
  have h1 : 2 + j = (j + 1) + 1 := by omega
  rw [shn, h1, extendCfg_cons_succ, extendCfg_cons_succ]

private theorem countCfg_congr {N : Nat} (P Q : (Fin N → Bool) → Bool) (h : ∀ f, P f = Q f) :
    countCfg N P = countCfg N Q := by
  induction N with
  | zero => simp [countCfg, h]
  | succ N ih =>
    simp only [countCfg]
    rw [ih _ _ (fun f => h (consCfg false f)), ih _ _ (fun f => h (consCfg true f))]

private theorem countCfg_const_false (N : Nat) : countCfg N (fun _ => false) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [countCfg, ih]

private theorem countCfg_add {N : Nat} (P Q : (Fin N → Bool) → Bool)
    (hdisj : ∀ f, (P f && Q f) = false) :
    countCfg N (fun f => P f || Q f) = countCfg N P + countCfg N Q := by
  induction N with
  | zero =>
    simp only [countCfg]
    have hbool : ∀ a b : Bool, (a && b) = false →
        (if (a || b) then 1 else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
      intro a b; cases a <;> cases b <;> decide
    exact hbool _ _ (hdisj (fun i => Fin.elim0 i))
  | succ N ih =>
    simp only [countCfg]
    rw [ih (fun f => P (consCfg false f)) (fun f => Q (consCfg false f))
           (fun f => hdisj (consCfg false f)),
        ih (fun f => P (consCfg true f)) (fun f => Q (consCfg true f))
           (fun f => hdisj (consCfg true f))]
    omega

private theorem countCfg_ignore_head {N : Nat} (P : (Fin N → Bool) → Bool) :
    countCfg (N + 1) (fun f => P (tailCfg f)) = 2 * countCfg N P := by
  have htail : ∀ b (f : Fin N → Bool), tailCfg (consCfg b f) = f := by
    intro b f; funext i; rfl
  simp only [countCfg, htail]
  change countCfg N P + countCfg N P = 2 * countCfg N P
  omega

private theorem countCfg_unique {N : Nat} (P : (Fin N → Bool) → Bool) (f0 : Fin N → Bool)
    (hf0 : P f0 = true) (huniq : ∀ f, P f = true → f = f0) :
    countCfg N P = 1 := by
  induction N with
  | zero =>
    have heq : f0 = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    subst heq
    simp [countCfg, hf0]
  | succ N ih =>
    simp only [countCfg]
    have hdecomp : f0 = consCfg (f0 ⟨0, Nat.zero_lt_succ N⟩) (tailCfg f0) := by
      funext ⟨i, hi⟩
      cases i <;> rfl
    cases hb : f0 ⟨0, Nat.zero_lt_succ N⟩
    · have hfalse : P (consCfg false (tailCfg f0)) = true := by
        have h1 : consCfg false (tailCfg f0) = f0 := by rw [← hb]; exact hdecomp.symm
        rw [h1]; exact hf0
      have h1 : countCfg N (fun f => P (consCfg false f)) = 1 := by
        apply ih _ (tailCfg f0) hfalse
        intro f hf
        have hEq := huniq (consCfg false f) hf
        funext i
        exact congrFun hEq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have h2 : countCfg N (fun f => P (consCfg true f)) = 0 := by
        rw [countCfg_congr _ (fun _ => false), countCfg_const_false]
        intro f
        cases htf : P (consCfg true f)
        · rfl
        · have hEq := huniq (consCfg true f) htf
          have h0 := congrFun hEq ⟨0, Nat.zero_lt_succ N⟩
          rw [hb] at h0
          simp [consCfg] at h0
      omega
    · have htrue : P (consCfg true (tailCfg f0)) = true := by
        have h1 : consCfg true (tailCfg f0) = f0 := by rw [← hb]; exact hdecomp.symm
        rw [h1]; exact hf0
      have h1 : countCfg N (fun f => P (consCfg false f)) = 0 := by
        rw [countCfg_congr _ (fun _ => false), countCfg_const_false]
        intro f
        cases hff : P (consCfg false f)
        · rfl
        · have hEq := huniq (consCfg false f) hff
          have h0 := congrFun hEq ⟨0, Nat.zero_lt_succ N⟩
          rw [hb] at h0
          simp [consCfg] at h0
      have h2 : countCfg N (fun f => P (consCfg true f)) = 1 := by
        apply ih _ (tailCfg f0) htrue
        intro f hf
        have hEq := huniq (consCfg true f) hf
        funext i
        exact congrFun hEq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      omega

private theorem decodeCfg_encodeCfg (k : Nat) (f : Fin k → Bool) :
    decodeCfg k (encodeCfg k f) = f := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [decodeCfg, encodeCfg, consCfg]
      cases f ⟨0, Nat.zero_lt_succ k⟩ <;> simp
    | succ i =>
      have hdiv : ((if f ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + 2 * encodeCfg k (tailCfg f)) / 2 =
          encodeCfg k (tailCfg f) := by
        cases f ⟨0, Nat.zero_lt_succ k⟩ <;> simp <;> omega
      simp only [decodeCfg, encodeCfg, consCfg, hdiv]
      exact congrFun (ih (tailCfg f)) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private theorem encodeCfg_lt (k : Nat) (f : Fin k → Bool) : encodeCfg k f < 2 ^ k := by
  induction k with
  | zero => simp [encodeCfg]
  | succ k ih =>
    have h1 := ih (tailCfg f)
    simp only [encodeCfg, Nat.pow_succ]
    cases f ⟨0, Nat.zero_lt_succ k⟩ <;> simp <;> omega

private theorem encodeCfg_decodeCfg (k n : Nat) (hn : n < 2 ^ k) :
    encodeCfg k (decodeCfg k n) = n := by
  induction k generalizing n with
  | zero => simp [encodeCfg]; omega
  | succ k ih =>
    have hdiv : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
    have htail : tailCfg (decodeCfg (k + 1) n) = decodeCfg k (n / 2) := by
      funext i; rfl
    simp only [encodeCfg, htail, ih (n / 2) hdiv]
    simp only [decodeCfg, consCfg]
    by_cases hmod : n % 2 = 1
    · simp [hmod]; omega
    · have h0 : n % 2 = 0 := by omega
      simp [h0]; omega

private theorem countCfg_eq_filter_range (k : Nat) (R : (Fin k → Bool) → Bool) :
    countCfg k R = ((List.range (2 ^ k)).filter (fun n => R (decodeCfg k n))).length := by
  induction k with
  | zero =>
    have h1 : List.range (2 ^ 0) = [0] := rfl
    rw [h1]
    simp only [countCfg, List.filter_cons, List.filter_nil]
    have hdec : decodeCfg 0 0 = fun i => Fin.elim0 i := rfl
    rw [hdec]
    cases R (fun i => Fin.elim0 i) <;> rfl
  | succ k ih =>
    simp only [countCfg, ih]
    have hpart : ∀ (m : Nat) (F : Nat → Bool),
        ((List.range (2 * m)).filter F).length =
        ((List.range m).filter (fun i => F (2 * i))).length +
        ((List.range m).filter (fun i => F (2 * i + 1))).length := by
      intro m F
      induction m with
      | zero => simp
      | succ m ihm =>
        have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h1, List.range_succ, List.range_succ, List.range_succ]
        simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
        rw [ihm]
        cases F (2 * m) <;> cases F (2 * m + 1) <;> simp <;> omega
    rw [Nat.pow_succ, Nat.mul_comm, hpart (2 ^ k)]
    congr 1
    · congr 1
      apply List.filter_congr
      intro i _
      have h1 : (2 * i) % 2 = 0 := by omega
      have h2 : (2 * i) / 2 = i := by omega
      simp [decodeCfg, h1, h2]
    · congr 1
      apply List.filter_congr
      intro i _
      have h1 : (2 * i + 1) % 2 = 1 := by omega
      have h2 : (2 * i + 1) / 2 = i := by omega
      simp [decodeCfg, h1, h2]

private theorem countCfg_bijection {N : Nat} (e : (Fin N → Bool) → (Fin N → Bool))
    (he : ∀ f, e (e f) = f) (P Q : (Fin N → Bool) → Bool)
    (hPQ : ∀ f, P f = Q (e f)) :
    countCfg N P = countCfg N Q := by
  rw [countCfg_eq_filter_range N P, countCfg_eq_filter_range N Q]
  let phi : Nat → Nat := fun n => encodeCfg N (e (decodeCfg N n))
  have hphi_lt : ∀ n, phi n < 2 ^ N := fun n => encodeCfg_lt N _
  have hphi_invol : ∀ n, n < 2 ^ N → phi (phi n) = n := by
    intro n hn
    simp only [phi, decodeCfg_encodeCfg, he, encodeCfg_decodeCfg N n hn]
  have hphi_PQ : ∀ n, P (decodeCfg N n) = Q (decodeCfg N (phi n)) := by
    intro n
    simp only [phi, decodeCfg_encodeCfg, hPQ]
  have hle : ∀ (A B : Nat → Bool) (g : Nat → Nat),
      (∀ n, n < 2 ^ N → g n < 2 ^ N) →
      (∀ n m, n < 2 ^ N → m < 2 ^ N → g n = g m → n = m) →
      (∀ n, n < 2 ^ N → A n = true → B (g n) = true) →
      ((List.range (2 ^ N)).filter A).length ≤ ((List.range (2 ^ N)).filter B).length := by
    intro A B g hglt hginj hAB
    let lA := (List.range (2 ^ N)).filter A
    let lB := (List.range (2 ^ N)).filter B
    have hndA : lA.Nodup := List.Pairwise.filter A List.nodup_range
    have hndMap : (lA.map g).Nodup := by
      have hmap : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → (l.map g).Nodup := by
        intro l
        induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons a l ihl =>
          intro hnd hinj
          have ⟨hna, hndl⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons]
          refine List.nodup_cons.mpr ⟨?_, ihl hndl (fun x hx y hy =>
            hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
          intro hm
          obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
          have heq : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
          exact hna (heq ▸ hb)
      apply hmap lA hndA
      intro x hx y hy hxy
      have hx' : x < 2 ^ N := List.mem_range.mp (List.mem_filter.mp hx).1
      have hy' : y < 2 ^ N := List.mem_range.mp (List.mem_filter.mp hy).1
      exact hginj x y hx' hy' hxy
    have hsub : lA.map g ⊆ lB := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      have hx' := List.mem_filter.mp hx
      have hxlt : x < 2 ^ N := List.mem_range.mp hx'.1
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hglt x hxlt), hAB x hxlt hx'.2⟩
    have := List.Nodup.length_le_of_subset hndMap hsub
    simpa [List.length_map] using this
  have h1 := hle (fun n => P (decodeCfg N n)) (fun n => Q (decodeCfg N n)) phi
    (fun n _ => hphi_lt n)
    (fun n m hn hm hnm => by
      have := congrArg phi hnm
      rw [hphi_invol n hn, hphi_invol m hm] at this
      exact this)
    (fun n _ hP => by rw [← hphi_PQ n]; exact hP)
  have h2 := hle (fun n => Q (decodeCfg N n)) (fun n => P (decodeCfg N n)) phi
    (fun n _ => hphi_lt n)
    (fun n m hn hm hnm => by
      have := congrArg phi hnm
      rw [hphi_invol n hn, hphi_invol m hm] at this
      exact this)
    (fun n hn hQ => by
      rw [hphi_PQ (phi n), hphi_invol n hn]
      exact hQ)
  omega


/-! ## Section 2: All-16 Left-Permutive Fiber Duality and Rule 30 Top-Bit Symmetry -/

/-- Rest-frame `w × t` spacetime strip on `x : Nat → Bool` with origin offset `off`. -/
def stripF (g : Bool → Bool → Bool) (off w t : Nat) (x : Nat → Bool) : Fin t → Fin w → Bool :=
  fun s j => Nat.repeat (lpStep g) s.val x (off - s.val + j.val)

/-- Extra right boundary column of height `t - 1` adjacent to `stripF`. -/
def colRightF (g : Bool → Bool → Bool) (off w t : Nat) (x : Nat → Bool) : Fin (t - 1) → Bool :=
  fun s => Nat.repeat (lpStep g) s.val x (off - s.val + w)

/-- Light-speed `w × t` spacetime strip on `x : Nat → Bool`. -/
def stripT (g : Bool → Bool → Bool) (w t : Nat) (x : Nat → Bool) : Fin t → Fin w → Bool :=
  fun s j => Nat.repeat (lpStep g) s.val x j.val

/-- Extra right boundary column of height `t - 1` adjacent to `stripT`. -/
def colRightT (g : Bool → Bool → Bool) (w t : Nat) (x : Nat → Bool) : Fin (t - 1) → Bool :=
  fun s => Nat.repeat (lpStep g) s.val x w

/-- Top row prefix of length `w - 1` at time `t - 1` in the light-speed frame. -/
def topPrefixT (g : Bool → Bool → Bool) (w t : Nat) (x : Nat → Bool) : Fin (w - 1) → Bool :=
  fun j => Nat.repeat (lpStep g) (t - 1) x j.val

/-- Boolean equality on finite two-dimensional Boolean grids `Fin a → Fin b → Bool`. -/
def eqGrid {a b : Nat} (A B : Fin a → Fin b → Bool) : Bool :=
  (List.finRange a).all (fun i => (List.finRange b).all (fun j => A i j == B i j))

/-- Deterministic toggle on width-2 height-`(t - 1)` strips flipping `(t - 2, 1)` and, for `3 ≤ t`,
`(t - 3, 0)`. -/
def toggleW2 (t : Nat) (W : Fin (t - 1) → Fin 2 → Bool) : Fin (t - 1) → Fin 2 → Bool :=
  fun s j =>
    if (s.val = t - 2 ∧ j.val = 1) ∨ (3 ≤ t ∧ s.val = t - 3 ∧ j.val = 0)
    then !(W s j) else W s j

private theorem eqVec_iff {a : Nat} (A B : Fin a → Bool) :
    ((List.finRange a).all (fun i => A i == B i)) = true ↔ A = B := by
  simp only [List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

private theorem eqGrid_iff {a b : Nat} (A B : Fin a → Fin b → Bool) :
    eqGrid A B = true ↔ A = B := by
  simp only [eqGrid, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
  exact ⟨fun h => funext (fun i => funext (h i)), fun h i j => congrFun (congrFun h i) j⟩

private theorem rest_frame_four_way_fiber_split (g : Bool → Bool → Bool) (w t : Nat)
    (hw : 2 ≤ w) (ht : 2 ≤ t)
    (x0 : Fin ((w + 2 * (t - 2)) + 2) → Bool) :
    let W0 := stripF g (t - 1) w t (extendCfg x0)
    let C0 := colRightF g (t - 1) w t (extendCfg x0)
    let Wparent0 := stripF g (t - 2) w (t - 1) (extendCfg (tailCfg (tailCfg x0)))
    countCfg ((w + 2 * (t - 2)) + 2)
      (fun x => eqGrid (stripF g (t - 1) w t (extendCfg x)) W0 &&
                (List.finRange (t - 1)).all (fun s => colRightF g (t - 1) w t (extendCfg x) s == C0 s)) =
    countCfg (w + 2 * (t - 2))
      (fun tail => eqGrid (stripF g (t - 2) w (t - 1) (extendCfg tail)) Wparent0) ∧
    countCfg ((w + 2 * (t - 2)) + 2)
      (fun x => eqGrid (stripF g (t - 2) w (t - 1) (extendCfg (tailCfg (tailCfg x)))) Wparent0) =
    4 * countCfg (w + 2 * (t - 2))
      (fun tail => eqGrid (stripF g (t - 2) w (t - 1) (extendCfg tail)) Wparent0) := by
  intro W0 C0 Wparent0
  let M := w + 2 * (t - 2)
  have hright : ∀ (b0 b1 : Bool) (tail : Fin M → Bool) (s : Fin (t - 1)) (j : Fin w),
      Nat.repeat (lpStep g) s.val (extendCfg (consCfg b0 (consCfg b1 tail))) (t - 1 - s.val + (j.val + 1)) =
      stripF g (t - 2) w (t - 1) (extendCfg tail) s j := by
    intro b0 b1 tail s j
    have hidx : t - 1 - s.val + (j.val + 1) = 2 + (t - 2 - s.val + j.val) := by omega
    rw [hidx]
    have hshift := congrFun (lpIter_shn g s.val 2 (extendCfg (consCfg b0 (consCfg b1 tail))))
      (t - 2 - s.val + j.val)
    rw [shn_two_extendCfg_cons] at hshift
    exact hshift.symm
  have hmatch_iff : ∀ (b0 b1 : Bool) (tail : Fin M → Bool),
      (stripF g (t - 1) w t (extendCfg (consCfg b0 (consCfg b1 tail))) = W0 ∧
       colRightF g (t - 1) w t (extendCfg (consCfg b0 (consCfg b1 tail))) = C0) ↔
      (stripF g (t - 2) w (t - 1) (extendCfg tail) = Wparent0 ∧
       Nat.repeat (lpStep g) (t - 2) (extendCfg (consCfg b0 (consCfg b1 tail))) 1 =
         W0 ⟨t - 2, by omega⟩ ⟨0, by omega⟩ ∧
       Nat.repeat (lpStep g) (t - 1) (extendCfg (consCfg b0 (consCfg b1 tail))) 0 =
         W0 ⟨t - 1, by omega⟩ ⟨0, by omega⟩) := by
    intro b0 b1 tail
    let x := extendCfg (consCfg b0 (consCfg b1 tail))
    have hx0_decomp : x0 = consCfg (x0 ⟨0, by omega⟩) (consCfg (x0 ⟨1, by omega⟩) (tailCfg (tailCfg x0))) := by
      funext ⟨i, hi⟩
      match i with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => rfl
    constructor
    · rintro ⟨hW, hC⟩
      refine ⟨?_, ?_, ?_⟩
      · funext s j
        rw [← hright b0 b1 tail s j]
        have h0 := hright (x0 ⟨0, by omega⟩) (x0 ⟨1, by omega⟩) (tailCfg (tailCfg x0)) s j
        rw [← hx0_decomp] at h0
        change Nat.repeat (lpStep g) s.val (extendCfg (consCfg b0 (consCfg b1 tail))) (t - 1 - s.val + (j.val + 1)) =
               stripF g (t - 2) w (t - 1) (extendCfg (tailCfg (tailCfg x0))) s j
        rw [← h0]
        by_cases hj : j.val + 1 < w
        · exact congrFun (congrFun hW ⟨s.val, by omega⟩) ⟨j.val + 1, hj⟩
        · have hjw : j.val + 1 = w := by omega
          simpa [C0, colRightF, hjw] using congrFun hC s
      · have := congrFun (congrFun hW ⟨t - 2, by omega⟩) ⟨0, by omega⟩
        simpa [stripF, show t - 1 - (t - 2) + 0 = 1 by omega] using this
      · have := congrFun (congrFun hW ⟨t - 1, by omega⟩) ⟨0, by omega⟩
        simpa [stripF, show t - 1 - (t - 1) + 0 = 0 by omega] using this
    · rintro ⟨hWp, htop1, htop0⟩
      have hcols1w : ∀ (s : Fin (t - 1)) (j : Fin w),
          Nat.repeat (lpStep g) s.val x (t - 1 - s.val + (j.val + 1)) =
          Nat.repeat (lpStep g) s.val (extendCfg x0) (t - 1 - s.val + (j.val + 1)) := by
        intro s j
        rw [hright b0 b1 tail s j, hWp]
        have h0 := hright (x0 ⟨0, by omega⟩) (x0 ⟨1, by omega⟩) (tailCfg (tailCfg x0)) s j
        rw [← hx0_decomp] at h0
        exact h0.symm
      have hcol0_early : ∀ (s : Nat), s < t - 2 →
          Nat.repeat (lpStep g) s x (t - 1 - s) = Nat.repeat (lpStep g) s (extendCfg x0) (t - 1 - s) := by
        intro s hs
        have hstep_x : Nat.repeat (lpStep g) (s + 1) x (t - 1 - s) =
            xor (Nat.repeat (lpStep g) s x (t - 1 - s))
                (g (Nat.repeat (lpStep g) s x (t - 1 - s + 1)) (Nat.repeat (lpStep g) s x (t - 1 - s + 2))) := rfl
        have hstep_0 : Nat.repeat (lpStep g) (s + 1) (extendCfg x0) (t - 1 - s) =
            xor (Nat.repeat (lpStep g) s (extendCfg x0) (t - 1 - s))
                (g (Nat.repeat (lpStep g) s (extendCfg x0) (t - 1 - s + 1))
                   (Nat.repeat (lpStep g) s (extendCfg x0) (t - 1 - s + 2))) := rfl
        have ha : Nat.repeat (lpStep g) (s + 1) x (t - 1 - s) = Nat.repeat (lpStep g) (s + 1) (extendCfg x0) (t - 1 - s) := by
          have := hcols1w ⟨s + 1, by omega⟩ ⟨0, by omega⟩
          simpa [show t - 1 - (s + 1) + (0 + 1) = t - 1 - s by omega] using this
        have hb : Nat.repeat (lpStep g) s x (t - 1 - s + 1) = Nat.repeat (lpStep g) s (extendCfg x0) (t - 1 - s + 1) :=
          hcols1w ⟨s, by omega⟩ ⟨0, by omega⟩
        have hc : Nat.repeat (lpStep g) s x (t - 1 - s + 2) = Nat.repeat (lpStep g) s (extendCfg x0) (t - 1 - s + 2) :=
          hcols1w ⟨s, by omega⟩ ⟨1, by omega⟩
        rw [hb, hc] at hstep_x
        rw [hstep_x, hstep_0] at ha
        revert ha
        cases Nat.repeat (lpStep g) s x (t - 1 - s) <;> cases Nat.repeat (lpStep g) s (extendCfg x0) (t - 1 - s) <;>
          cases g (Nat.repeat (lpStep g) s (extendCfg x0) (t - 1 - s + 1))
                  (Nat.repeat (lpStep g) s (extendCfg x0) (t - 1 - s + 2)) <;> decide
      have hrow_t2 : ∀ j, j ≤ w →
          Nat.repeat (lpStep g) (t - 2) x (1 + j) = Nat.repeat (lpStep g) (t - 2) (extendCfg x0) (1 + j) := by
        intro j hj
        cases j with
        | zero =>
          simpa [W0, stripF, show t - 1 - (t - 2) + 0 = 1 by omega] using htop1
        | succ j =>
          have := hcols1w ⟨t - 2, by omega⟩ ⟨j, by omega⟩
          simpa [show t - 1 - (t - 2) + (j + 1) = 1 + (j + 1) by omega] using this
      constructor
      · funext ⟨s, hs⟩ ⟨j, hj⟩
        by_cases hst : s < t - 1
        · cases j with
          | zero =>
            by_cases hst2 : s < t - 2
            · simpa [W0, stripF] using hcol0_early s hst2
            · have hs_eq : s = t - 2 := by omega
              subst hs_eq
              simpa [W0, stripF, show t - 1 - (t - 2) + 0 = 1 by omega] using htop1
          | succ j =>
            simpa [W0, stripF] using hcols1w ⟨s, hst⟩ ⟨j, by omega⟩
        · have hs_eq : s = t - 1 := by omega
          subst hs_eq
          cases j with
          | zero =>
            simpa [W0, stripF, show t - 1 - (t - 1) + 0 = 0 by omega] using htop0
          | succ j =>
            change Nat.repeat (lpStep g) (t - 1) x (t - 1 - (t - 1) + (j + 1)) =
                   Nat.repeat (lpStep g) (t - 1) (extendCfg x0) (t - 1 - (t - 1) + (j + 1))
            rw [show t - 1 - (t - 1) + (j + 1) = j + 1 by omega,
                show t - 1 = (t - 2) + 1 by omega]
            simp only [Nat.repeat, lpStep]
            have h0 := hrow_t2 j (by omega)
            have h1 := hrow_t2 (j + 1) (by omega)
            have h2 := hrow_t2 (j + 2) (by omega)
            simp only [show 1 + j = j + 1 by omega, show 1 + (j + 1) = j + 2 by omega,
                       show 1 + (j + 2) = j + 3 by omega] at h0 h1 h2
            rw [h0, h1, h2]
      · funext s
        have := hcols1w s ⟨w - 1, by omega⟩
        simpa [C0, colRightF, show w - 1 + 1 = w by omega] using this
  have hb1_toggle : ∀ b0 (tail : Fin M → Bool),
      Nat.repeat (lpStep g) (t - 2) (extendCfg (consCfg b0 (consCfg true tail))) 1 =
      !(Nat.repeat (lpStep g) (t - 2) (extendCfg (consCfg b0 (consCfg false tail))) 1) := by
    intro b0 tail
    have hfl : extendCfg (consCfg b0 (consCfg true tail)) =
        flipAt (extendCfg (consCfg b0 (consCfg false tail))) 1 := by
      funext k
      match k with
      | 0 => simp [flipAt, extendCfg_cons_zero]
      | 1 => simp [flipAt, extendCfg_cons_succ, extendCfg_cons_zero]
      | k + 2 =>
        have h1 : extendCfg (consCfg b0 (consCfg true tail)) (k + 2) = extendCfg tail k := by
          rw [extendCfg_cons_succ, extendCfg_cons_succ]
        have h2 : extendCfg (consCfg b0 (consCfg false tail)) (k + 2) = extendCfg tail k := by
          rw [extendCfg_cons_succ, extendCfg_cons_succ]
        simp [flipAt, h1, h2]
    rw [hfl]
    exact lpIter_flipAt_left g (t - 2) 1 _
  have hb1_indep_b0 : ∀ b1 (tail : Fin M → Bool),
      Nat.repeat (lpStep g) (t - 2) (extendCfg (consCfg true (consCfg b1 tail))) 1 =
      Nat.repeat (lpStep g) (t - 2) (extendCfg (consCfg false (consCfg b1 tail))) 1 := by
    intro b1 tail
    apply lpIter_congr_cone
    intro i hi _
    cases i with
    | zero => omega
    | succ i => simp [extendCfg_cons_succ]
  have hb0_toggle : ∀ b1 (tail : Fin M → Bool),
      Nat.repeat (lpStep g) (t - 1) (extendCfg (consCfg true (consCfg b1 tail))) 0 =
      !(Nat.repeat (lpStep g) (t - 1) (extendCfg (consCfg false (consCfg b1 tail))) 0) := by
    intro b1 tail
    have hfl : extendCfg (consCfg true (consCfg b1 tail)) =
        flipAt (extendCfg (consCfg false (consCfg b1 tail))) 0 := by
      funext k
      cases k with
      | zero => simp [flipAt, extendCfg_cons_zero]
      | succ k => simp [flipAt, extendCfg_cons_succ]
    rw [hfl]
    exact lpIter_flipAt_left g (t - 1) 0 _
  have hsum4 : ∀ (K : Nat) (A00 A01 A10 A11 B : (Fin K → Bool) → Bool),
      (∀ f, (if A00 f then 1 else 0) + (if A01 f then 1 else 0) +
            ((if A10 f then 1 else 0) + (if A11 f then 1 else 0)) =
            (if B f then 1 else 0)) →
      (countCfg K A00 + countCfg K A01) + (countCfg K A10 + countCfg K A11) = countCfg K B := by
    intro K
    induction K with
    | zero =>
      intro A00 A01 A10 A11 B h
      simp only [countCfg]; exact h (fun i => Fin.elim0 i)
    | succ K ihK =>
      intro A00 A01 A10 A11 B h
      simp only [countCfg]
      have h1 := ihK (fun f => A00 (consCfg false f)) (fun f => A01 (consCfg false f))
                     (fun f => A10 (consCfg false f)) (fun f => A11 (consCfg false f))
                     (fun f => B (consCfg false f)) (fun f => h (consCfg false f))
      have h2 := ihK (fun f => A00 (consCfg true f)) (fun f => A01 (consCfg true f))
                     (fun f => A10 (consCfg true f)) (fun f => A11 (consCfg true f))
                     (fun f => B (consCfg true f)) (fun f => h (consCfg true f))
      omega
  constructor
  · simp only [countCfg]
    apply hsum4 M
    intro tail
    have hiff : ∀ b0 b1,
        (eqGrid (stripF g (t - 1) w t (extendCfg (consCfg b0 (consCfg b1 tail)))) W0 &&
         (List.finRange (t - 1)).all (fun s => colRightF g (t - 1) w t (extendCfg (consCfg b0 (consCfg b1 tail))) s == C0 s)) =
        (eqGrid (stripF g (t - 2) w (t - 1) (extendCfg tail)) Wparent0 &&
         (Nat.repeat (lpStep g) (t - 2) (extendCfg (consCfg b0 (consCfg b1 tail))) 1 == W0 ⟨t - 2, by omega⟩ ⟨0, by omega⟩) &&
         (Nat.repeat (lpStep g) (t - 1) (extendCfg (consCfg b0 (consCfg b1 tail))) 0 == W0 ⟨t - 1, by omega⟩ ⟨0, by omega⟩)) := by
      intro b0 b1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, eqGrid_iff, eqVec_iff, beq_iff_eq, and_assoc]
      exact hmatch_iff b0 b1 tail
    rw [hiff false false, hiff false true, hiff true false, hiff true true]
    rw [hb1_indep_b0 false tail, hb1_indep_b0 true tail,
        hb1_toggle false tail, hb0_toggle false tail, hb0_toggle true tail]
    cases eqGrid (stripF g (t - 2) w (t - 1) (extendCfg tail)) Wparent0 <;>
      cases Nat.repeat (lpStep g) (t - 2) (extendCfg (consCfg false (consCfg false tail))) 1 <;>
      cases Nat.repeat (lpStep g) (t - 1) (extendCfg (consCfg false (consCfg false tail))) 0 <;>
      cases Nat.repeat (lpStep g) (t - 1) (extendCfg (consCfg false (consCfg true tail))) 0 <;>
      cases W0 ⟨t - 2, by omega⟩ ⟨0, by omega⟩ <;>
      cases W0 ⟨t - 1, by omega⟩ ⟨0, by omega⟩ <;> rfl
  · rw [countCfg_ignore_head (fun f => eqGrid (stripF g (t - 2) w (t - 1) (extendCfg (tailCfg f))) Wparent0),
        countCfg_ignore_head (fun tail => eqGrid (stripF g (t - 2) w (t - 1) (extendCfg tail)) Wparent0)]
    omega

private theorem light_speed_two_way_fiber_split (g : Bool → Bool → Bool) (w t : Nat)
    (hw : 2 ≤ w) (ht : 2 ≤ t)
    (x0 : Fin ((w + 2 * (t - 1) - 1) + 1) → Bool) :
    let W0 := stripT g w t (extendCfg x0)
    let C0 := colRightT g w t (extendCfg x0)
    let Wp0 := stripT g w (t - 1) (extendCfg (tailCfg x0))
    let Tp0 := topPrefixT g w t (extendCfg (tailCfg x0))
    countCfg ((w + 2 * (t - 1) - 1) + 1)
      (fun x => eqGrid (stripT g w t (extendCfg x)) W0 &&
                (List.finRange (t - 1)).all (fun s => colRightT g w t (extendCfg x) s == C0 s)) =
    countCfg (w + 2 * (t - 1) - 1)
      (fun tail => eqGrid (stripT g w (t - 1) (extendCfg tail)) Wp0 &&
                   (List.finRange (w - 1)).all (fun j => topPrefixT g w t (extendCfg tail) j == Tp0 j)) ∧
    countCfg ((w + 2 * (t - 1) - 1) + 1)
      (fun x => eqGrid (stripT g w (t - 1) (extendCfg (tailCfg x))) Wp0 &&
                (List.finRange (w - 1)).all (fun j => topPrefixT g w t (extendCfg (tailCfg x)) j == Tp0 j)) =
    2 * countCfg (w + 2 * (t - 1) - 1)
      (fun tail => eqGrid (stripT g w (t - 1) (extendCfg tail)) Wp0 &&
                   (List.finRange (w - 1)).all (fun j => topPrefixT g w t (extendCfg tail) j == Tp0 j)) := by
  intro W0 C0 Wp0 Tp0
  let M := w + 2 * (t - 1) - 1
  have hright : ∀ (b0 : Bool) (tail : Fin M → Bool) (s : Nat) (j : Nat),
      Nat.repeat (lpStep g) s (extendCfg (consCfg b0 tail)) (j + 1) = Nat.repeat (lpStep g) s (extendCfg tail) j := by
    intro b0 tail s j
    have hsh := congrFun (lpIter_shn g s 1 (extendCfg (consCfg b0 tail))) j
    rw [shn_one_extendCfg_cons] at hsh
    simpa [shn, Nat.add_comm] using hsh.symm
  have hx0_decomp : x0 = consCfg (x0 ⟨0, by omega⟩) (tailCfg x0) := by
    funext ⟨i, hi⟩; cases i <;> rfl
  have hmatch_iff : ∀ (b0 : Bool) (tail : Fin M → Bool),
      (stripT g w t (extendCfg (consCfg b0 tail)) = W0 ∧
       colRightT g w t (extendCfg (consCfg b0 tail)) = C0) ↔
      (b0 = x0 ⟨0, by omega⟩ ∧
       stripT g w (t - 1) (extendCfg tail) = Wp0 ∧
       topPrefixT g w t (extendCfg tail) = Tp0) := by
    intro b0 tail
    constructor
    · rintro ⟨hW, hC⟩
      refine ⟨?_, ?_, ?_⟩
      · have := congrFun (congrFun hW ⟨0, by omega⟩) ⟨0, by omega⟩
        simp only [stripT, Nat.repeat, extendCfg_cons_zero] at this
        have hx00 : extendCfg x0 0 = x0 ⟨0, by omega⟩ := by simp [extendCfg]
        exact this.trans hx00
      · funext s j
        change Nat.repeat (lpStep g) s.val (extendCfg tail) j.val = Nat.repeat (lpStep g) s.val (extendCfg (tailCfg x0)) j.val
        rw [← hright b0 tail s.val j.val]
        have h0 := hright (x0 ⟨0, by omega⟩) (tailCfg x0) s.val j.val
        rw [← hx0_decomp] at h0
        rw [← h0]
        by_cases hj : j.val + 1 < w
        · exact congrFun (congrFun hW ⟨s.val, by omega⟩) ⟨j.val + 1, hj⟩
        · have hjw : j.val + 1 = w := by omega
          simpa [C0, colRightT, hjw] using congrFun hC s
      · funext j
        change Nat.repeat (lpStep g) (t - 1) (extendCfg tail) j.val = Nat.repeat (lpStep g) (t - 1) (extendCfg (tailCfg x0)) j.val
        rw [← hright b0 tail (t - 1) j.val]
        have h0 := hright (x0 ⟨0, by omega⟩) (tailCfg x0) (t - 1) j.val
        rw [← hx0_decomp] at h0
        rw [← h0]
        exact congrFun (congrFun hW ⟨t - 1, by omega⟩) ⟨j.val + 1, by omega⟩
    · rintro ⟨hb0, hWp, hTp⟩
      have hcols1w : ∀ (s : Fin (t - 1)) (j : Fin w),
          Nat.repeat (lpStep g) s.val (extendCfg (consCfg b0 tail)) (j.val + 1) =
          Nat.repeat (lpStep g) s.val (extendCfg x0) (j.val + 1) := by
        intro s j
        rw [hright b0 tail s.val j.val]
        have h0 := hright (x0 ⟨0, by omega⟩) (tailCfg x0) s.val j.val
        rw [← hx0_decomp] at h0
        rw [h0]
        exact congrFun (congrFun hWp s) j
      have hcol0 : ∀ s, s < t →
          Nat.repeat (lpStep g) s (extendCfg (consCfg b0 tail)) 0 = Nat.repeat (lpStep g) s (extendCfg x0) 0 := by
        intro s
        induction s with
        | zero =>
          intro _
          simp only [Nat.repeat, extendCfg_cons_zero, hb0]
          simp [extendCfg]
        | succ s ih =>
          intro hs
          simp only [Nat.repeat, lpStep]
          rw [ih (by omega), hcols1w ⟨s, by omega⟩ ⟨0, by omega⟩, hcols1w ⟨s, by omega⟩ ⟨1, by omega⟩]
      constructor
      · funext ⟨s, hs⟩ ⟨j, hj⟩
        cases j with
        | zero => exact hcol0 s hs
        | succ j =>
          by_cases hst : s < t - 1
          · exact hcols1w ⟨s, hst⟩ ⟨j, by omega⟩
          · have hs_eq : s = t - 1 := by omega
            subst hs_eq
            change Nat.repeat (lpStep g) (t - 1) (extendCfg (consCfg b0 tail)) (j + 1) =
                   Nat.repeat (lpStep g) (t - 1) (extendCfg x0) (j + 1)
            rw [hright b0 tail (t - 1) j]
            have h0 := hright (x0 ⟨0, by omega⟩) (tailCfg x0) (t - 1) j
            rw [← hx0_decomp] at h0
            rw [h0]
            exact congrFun hTp ⟨j, by omega⟩
      · funext s
        simpa [C0, colRightT, show w - 1 + 1 = w by omega] using hcols1w s ⟨w - 1, by omega⟩
  constructor
  · simp only [countCfg]
    have hEqB : ∀ b0 (tail : Fin M → Bool),
        (eqGrid (stripT g w t (extendCfg (consCfg b0 tail))) W0 &&
         (List.finRange (t - 1)).all (fun s => colRightT g w t (extendCfg (consCfg b0 tail)) s == C0 s)) =
        ((b0 == x0 ⟨0, by omega⟩) &&
         eqGrid (stripT g w (t - 1) (extendCfg tail)) Wp0 &&
         (List.finRange (w - 1)).all (fun j => topPrefixT g w t (extendCfg tail) j == Tp0 j)) := by
      intro b0 tail
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, eqGrid_iff, eqVec_iff, beq_iff_eq, and_assoc]
      exact hmatch_iff b0 tail
    rw [countCfg_congr _ _ (hEqB false), countCfg_congr _ _ (hEqB true)]
    cases x0 ⟨0, by omega⟩
    · simp only [beq_self_eq_true, Bool.true_and]
      have h1 : countCfg M (fun tail => (true == false) &&
          eqGrid (stripT g w (t - 1) (extendCfg tail)) Wp0 &&
          (List.finRange (w - 1)).all (fun j => topPrefixT g w t (extendCfg tail) j == Tp0 j)) = 0 :=
        (countCfg_congr _ (fun _ => false) (fun _ => rfl)).trans (countCfg_const_false M)
      rw [h1, Nat.add_zero]
    · simp only [beq_self_eq_true, Bool.true_and]
      have h1 : countCfg M (fun tail => (false == true) &&
          eqGrid (stripT g w (t - 1) (extendCfg tail)) Wp0 &&
          (List.finRange (w - 1)).all (fun j => topPrefixT g w t (extendCfg tail) j == Tp0 j)) = 0 :=
        (countCfg_congr _ (fun _ => false) (fun _ => rfl)).trans (countCfg_const_false M)
      rw [h1, Nat.zero_add]
  · exact countCfg_ignore_head (fun tail =>
      eqGrid (stripT g w (t - 1) (extendCfg tail)) Wp0 &&
      (List.finRange (w - 1)).all (fun j => topPrefixT g w t (extendCfg tail) j == Tp0 j))

private def topBitInvolution (t : Nat) (x : Fin (2 * t) → Bool) : Fin (2 * t) → Bool :=
  let x2 : Fin (2 * t) → Bool := fun i => if i.val = 2 then !(x i) else x i
  let delta := xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 1)
                   (Nat.repeat (lpStep g30) (t - 2) (extendCfg x2) 1)
  if delta then (fun i => if i.val = 1 then !(x2 i) else x2 i) else x2

private theorem rule30_topbit_involution_fiber_eq (t : Nat) (ht : 2 ≤ t)
    (W : Fin (t - 1) → Fin 2 → Bool) (b : Bool) :
    countCfg (2 * t) (fun x =>
      eqGrid (stripF g30 (t - 1) 2 (t - 1) (extendCfg x)) W &&
      (Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 3 == b)) =
    countCfg (2 * t) (fun x =>
      eqGrid (stripF g30 (t - 1) 2 (t - 1) (extendCfg x)) (toggleW2 t W) &&
      (Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 3 == b)) := by
  have h1lt : 1 < 2 * t := by omega
  have h2lt : 2 < 2 * t := by omega
  let f1 : (Fin (2 * t) → Bool) → (Fin (2 * t) → Bool) :=
    fun x i => if i.val = 1 then !(x i) else x i
  let f2 : (Fin (2 * t) → Bool) → (Fin (2 * t) → Bool) :=
    fun x i => if i.val = 2 then !(x i) else x i
  have hf1_invol : ∀ x, f1 (f1 x) = x := by
    intro x; funext i; dsimp only [f1]; by_cases h : i.val = 1 <;> simp [h]
  have hf2_invol : ∀ x, f2 (f2 x) = x := by
    intro x; funext i; dsimp only [f2]; by_cases h : i.val = 2 <;> simp [h]
  have hf12_comm : ∀ x, f1 (f2 x) = f2 (f1 x) := by
    intro x; funext i; dsimp only [f1, f2]
    by_cases h1 : i.val = 1 <;> by_cases h2 : i.val = 2 <;> simp [h1, h2]
  have hext_f1 : ∀ x, extendCfg (f1 x) = flipAt (extendCfg x) 1 := by
    intro x; funext j; dsimp only [f1]
    by_cases hj : j < 2 * t
    · by_cases hj1 : j = 1
      · subst hj1; simp [extendCfg, flipAt, h1lt]
      · simp [extendCfg, flipAt, hj, hj1]
    · simp [extendCfg, flipAt, hj, show j ≠ 1 by omega]
  have hext_f2 : ∀ x, extendCfg (f2 x) = flipAt (extendCfg x) 2 := by
    intro x; funext j; dsimp only [f2]
    by_cases hj : j < 2 * t
    · by_cases hj2 : j = 2
      · subst hj2; simp [extendCfg, flipAt, h2lt]
      · simp [extendCfg, flipAt, hj, hj2]
    · simp [extendCfg, flipAt, hj, show j ≠ 2 by omega]
  have hdelta_f1 : ∀ x,
      xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f1 x)) 1)
          (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 (f1 x))) 1) =
      xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 1)
          (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 1) := by
    intro x
    rw [← hf12_comm, hext_f1, hext_f1, lpIter_flipAt_left, lpIter_flipAt_left]
    cases Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 1 <;>
      cases Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 1 <;> rfl
  have hinvol : ∀ x : Fin (2 * t) → Bool, topBitInvolution t (topBitInvolution t x) = x := by
    intro x
    let d := xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 1)
                 (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 1)
    by_cases hd : d = true
    · have h1 : topBitInvolution t x = f1 (f2 x) := by
        change (if d = true then f1 (f2 x) else f2 x) = f1 (f2 x)
        simp [hd]
      have hd2 : xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f1 (f2 x))) 1)
                     (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 (f1 (f2 x)))) 1) = true := by
        rw [hdelta_f1, hf2_invol, Bool.xor_comm]; exact hd
      rw [h1]
      change (if xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f1 (f2 x))) 1)
                     (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 (f1 (f2 x)))) 1) = true
              then f1 (f2 (f1 (f2 x))) else f2 (f1 (f2 x))) = x
      rw [hd2, ite_eq_left rfl, ← hf12_comm, hf2_invol, hf1_invol]
    · have hdf : d = false := by revert hd; cases d <;> decide
      have h1 : topBitInvolution t x = f2 x := by
        change (if d = true then f1 (f2 x) else f2 x) = f2 x
        simp [hdf]
      have hd2 : xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 1)
                     (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 (f2 x))) 1) = false := by
        rw [hf2_invol, Bool.xor_comm]; exact hdf
      rw [h1]
      change (if xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 1)
                     (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 (f2 x))) 1) = true
              then f1 (f2 (f2 x)) else f2 (f2 x)) = x
      rw [hd2]
      simp only [Bool.false_eq_true, ↓reduceIte, hf2_invol]
  have hinv_gt2 : ∀ (x : Fin (2 * t) → Bool) (i : Nat), 2 < i →
      extendCfg (topBitInvolution t x) i = extendCfg x i := by
    intro x i hi
    unfold topBitInvolution
    dsimp only
    split
    · change extendCfg (f1 (f2 x)) i = extendCfg x i
      rw [hext_f1, hext_f2, flipAt_ne (by omega), flipAt_ne (by omega)]
    · change extendCfg (f2 x) i = extendCfg x i
      rw [hext_f2, flipAt_ne (by omega)]
  have hinv_ge2 : ∀ (x : Fin (2 * t) → Bool) (i : Nat), 2 ≤ i →
      extendCfg (topBitInvolution t x) i = extendCfg (f2 x) i := by
    intro x i hi
    unfold topBitInvolution
    dsimp only
    split
    · change extendCfg (f1 (f2 x)) i = extendCfg (f2 x) i
      rw [hext_f1, flipAt_ne (by omega)]
    · rfl
  have hX2_eq : ∀ x : Fin (2 * t) → Bool,
      Nat.repeat (lpStep g30) (t - 2) (extendCfg (topBitInvolution t x)) 3 =
      Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 3 := by
    intro x
    apply lpIter_congr_cone
    intro i hi _
    exact hinv_gt2 x i (by omega)
  have hW_eq : ∀ x : Fin (2 * t) → Bool,
      stripF g30 (t - 1) 2 (t - 1) (extendCfg (topBitInvolution t x)) =
      toggleW2 t (stripF g30 (t - 1) 2 (t - 1) (extendCfg x)) := by
    intro x
    funext ⟨s, hs⟩ ⟨j, hj⟩
    simp only [stripF, toggleW2]
    by_cases hcase1 : s = t - 2 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := hcase1
      simp only [true_and, true_or, ↓reduceIte, show t - 1 - (t - 2) + 1 = 2 by omega]
      have hno1 : Nat.repeat (lpStep g30) (t - 2) (extendCfg (topBitInvolution t x)) 2 =
          Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 2 :=
        lpIter_congr_cone g30 (t - 2) _ _ 2 (fun i hi _ => hinv_ge2 x i hi)
      rw [hno1, hext_f2]
      exact lpIter_flipAt_left g30 (t - 2) 2 _
    · by_cases hcase2 : 3 ≤ t ∧ s = t - 3 ∧ j = 0
      · obtain ⟨ht3, rfl, rfl⟩ := hcase2
        simp only [hcase1, false_or, ht3, true_and, ↓reduceIte,
                   show t - 1 - (t - 3) + 0 = 2 by omega]
        have hno1 : Nat.repeat (lpStep g30) (t - 3) (extendCfg (topBitInvolution t x)) 2 =
            Nat.repeat (lpStep g30) (t - 3) (extendCfg (f2 x)) 2 :=
          lpIter_congr_cone g30 (t - 3) _ _ 2 (fun i hi _ => hinv_ge2 x i hi)
        rw [hno1, hext_f2]
        exact lpIter_flipAt_left g30 (t - 3) 2 _
      · simp only [hcase1, hcase2, or_self, ↓reduceIte]
        by_cases hcase0 : s = t - 2 ∧ j = 0
        · obtain ⟨rfl, rfl⟩ := hcase0
          rw [show t - 1 - (t - 2) + 0 = 1 by omega]
          let d := xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 1)
                       (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 1)
          by_cases hd : d = true
          · have hinv1 : topBitInvolution t x = f1 (f2 x) := by
              change (if d = true then f1 (f2 x) else f2 x) = f1 (f2 x); simp [hd]
            rw [hinv1, hext_f1, lpIter_flipAt_left]
            revert hd
            change (xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 1)
                        (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 1) = true) → _
            cases Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 1 <;>
              cases Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 1 <;> decide
          · have hdf : d = false := by revert hd; cases d <;> decide
            have hinv1 : topBitInvolution t x = f2 x := by
              change (if d = true then f1 (f2 x) else f2 x) = f2 x; simp [hdf]
            rw [hinv1]
            revert hdf
            change (xor (Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 1)
                        (Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 1) = false) → _
            cases Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 1 <;>
              cases Nat.repeat (lpStep g30) (t - 2) (extendCfg (f2 x)) 1 <;> decide
        · exact lpIter_congr_cone g30 s _ _ (t - 1 - s + j) (fun i hi _ => hinv_gt2 x i (by omega))
  have htoggle_invol : ∀ A, toggleW2 t (toggleW2 t A) = A := by
    intro A; funext s j; simp only [toggleW2]; split <;> simp
  apply countCfg_bijection (topBitInvolution t) hinvol
  intro x
  rw [hW_eq x, hX2_eq x]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, eqGrid_iff, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := congrArg (toggleW2 t) h1
    rw [htoggle_invol, htoggle_invol] at this
    exact this

/-- All-16 left-permutive spacetime-strip fiber duality and Rule 30 top-bit conditional symmetry.
Connects `Nat.repeat (lpStep g30)` directly to `Rule30Realization.evol` (`off ≥ s`), proves exact
4-to-1 rest-frame fiber splitting and 2-to-1 light-speed fiber splitting (with the light-speed
parent also fixing `topPrefixT`) for every `g : Bool → Bool → Bool`, every `w ≥ 2`, and every
`t ≥ 2`, and proves that for Rule 30 every height-`(t - 1)` width-2 rest strip `W` and eastern bit
`b` at `Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 3` have the same conditional fiber count
under `toggleW2 t W`. -/
theorem left_permutive_strip_fiber_duality_and_rule30_topbit_symmetry :
    (∀ (x : Int → Bool) (off s j : Nat), s ≤ off →
      Nat.repeat (lpStep g30) s (fun k => x ((k : Int) - (off : Int))) (off - s + j) =
      evol x s (j : Int)) ∧
    (∀ (g : Bool → Bool → Bool) (w t : Nat), 2 ≤ w → 2 ≤ t →
      ∀ (x0 : Fin ((w + 2 * (t - 2)) + 2) → Bool),
        let W0 := stripF g (t - 1) w t (extendCfg x0)
        let C0 := colRightF g (t - 1) w t (extendCfg x0)
        let Wparent0 := stripF g (t - 2) w (t - 1) (extendCfg (tailCfg (tailCfg x0)))
        countCfg ((w + 2 * (t - 2)) + 2)
          (fun x => eqGrid (stripF g (t - 1) w t (extendCfg x)) W0 &&
                    (List.finRange (t - 1)).all (fun s => colRightF g (t - 1) w t (extendCfg x) s == C0 s)) =
        countCfg (w + 2 * (t - 2))
          (fun tail => eqGrid (stripF g (t - 2) w (t - 1) (extendCfg tail)) Wparent0) ∧
        countCfg ((w + 2 * (t - 2)) + 2)
          (fun x => eqGrid (stripF g (t - 2) w (t - 1) (extendCfg (tailCfg (tailCfg x)))) Wparent0) =
        4 * countCfg (w + 2 * (t - 2))
          (fun tail => eqGrid (stripF g (t - 2) w (t - 1) (extendCfg tail)) Wparent0)) ∧
    (∀ (g : Bool → Bool → Bool) (w t : Nat), 2 ≤ w → 2 ≤ t →
      ∀ (x0 : Fin ((w + 2 * (t - 1) - 1) + 1) → Bool),
        let W0 := stripT g w t (extendCfg x0)
        let C0 := colRightT g w t (extendCfg x0)
        let Wp0 := stripT g w (t - 1) (extendCfg (tailCfg x0))
        let Tp0 := topPrefixT g w t (extendCfg (tailCfg x0))
        countCfg ((w + 2 * (t - 1) - 1) + 1)
          (fun x => eqGrid (stripT g w t (extendCfg x)) W0 &&
                    (List.finRange (t - 1)).all (fun s => colRightT g w t (extendCfg x) s == C0 s)) =
        countCfg (w + 2 * (t - 1) - 1)
          (fun tail => eqGrid (stripT g w (t - 1) (extendCfg tail)) Wp0 &&
                       (List.finRange (w - 1)).all (fun j => topPrefixT g w t (extendCfg tail) j == Tp0 j)) ∧
        countCfg ((w + 2 * (t - 1) - 1) + 1)
          (fun x => eqGrid (stripT g w (t - 1) (extendCfg (tailCfg x))) Wp0 &&
                    (List.finRange (w - 1)).all (fun j => topPrefixT g w t (extendCfg (tailCfg x)) j == Tp0 j)) =
        2 * countCfg (w + 2 * (t - 1) - 1)
          (fun tail => eqGrid (stripT g w (t - 1) (extendCfg tail)) Wp0 &&
                       (List.finRange (w - 1)).all (fun j => topPrefixT g w t (extendCfg tail) j == Tp0 j))) ∧
    (∀ (t : Nat), 2 ≤ t → ∀ (W : Fin (t - 1) → Fin 2 → Bool) (b : Bool),
      countCfg (2 * t) (fun x =>
        eqGrid (stripF g30 (t - 1) 2 (t - 1) (extendCfg x)) W &&
        (Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 3 == b)) =
      countCfg (2 * t) (fun x =>
        eqGrid (stripF g30 (t - 1) 2 (t - 1) (extendCfg x)) (toggleW2 t W) &&
        (Nat.repeat (lpStep g30) (t - 2) (extendCfg x) 3 == b))) := by
  refine ⟨?_, rest_frame_four_way_fiber_split, light_speed_two_way_fiber_split,
          rule30_topbit_involution_fiber_eq⟩
  intro x off s j hs
  have h1 := lpIter_rule30_eq_evol s x (-(off : Int)) (off - s + j)
  have hfn : (fun k : Nat => x (-(off : Int) + (k : Int))) =
      (fun k : Nat => x ((k : Int) - (off : Int))) := by
    funext k; congr 1; omega
  rw [hfn] at h1
  rw [h1]
  congr 1
  omega


/-! ## Section 3: Impenetrable Alternating Wall and Exact Max-Atom Multiplicity on Rule 30 -/

/-- Alternating `(01)` left half-line ending with `true` at site `w - 1`, followed by an arbitrary
eastern tail `z : Nat → Bool` on `i > w - 1`. -/
def altWallAt (w : Nat) (z : Nat → Bool) (i : Int) : Bool :=
  if i ≤ (w - 1 : Int) then decide ((i - (w - 1 : Int)) % 2 = 0)
  else z ((i - (w - 1 : Int)).toNat - 1)

/-- Impenetrable alternating wall and uniqueness of left/base completions on
`Rule30Realization.evol` and `stripF g30`. For every `w ≥ 1` and `t ≥ 1`: (1) `altWallAt w z`
keeps the alternating half-line fixed at every `i ≤ w - 1` and every time `t : Nat` regardless of
`z`; (2) any two eastern tails `z1, z2` on `altWallAt w` produce the identical `w × t` spacetime
strip under `evol` and `stripF g30`; and (3) any two configurations agreeing on the eastern
tail `[w, w + t - 2]`, on the base segment `[0, w - 1]`, and on column `0` over `0 ≤ s < t` must
agree on all `t + w - 1` cells `[-(t - 1), w - 1]`. -/
theorem impenetrable_alternating_wall_and_rule30_exact_max_atom :
    (∀ (w : Nat) (z : Nat → Bool) (t : Nat) (i : Int), i ≤ (w - 1 : Int) →
      evol (altWallAt w z) t i = decide ((i - (w - 1 : Int)) % 2 = 0)) ∧
    (∀ (w t : Nat) (z1 z2 : Nat → Bool), 1 ≤ w → 1 ≤ t →
      (∀ (s : Nat) (j : Int), s < t → 0 ≤ j → j ≤ (w - 1 : Int) →
        evol (altWallAt w z1) s j = evol (altWallAt w z2) s j) ∧
      stripF g30 (t - 1) w t (fun k => altWallAt w z1 ((k : Int) - ((t - 1 : Nat) : Int))) =
      stripF g30 (t - 1) w t (fun k => altWallAt w z2 ((k : Int) - ((t - 1 : Nat) : Int)))) ∧
    (∀ (w t : Nat) (x y : Int → Bool), 1 ≤ w → 1 ≤ t →
      (∀ j : Int, (w : Int) ≤ j → j ≤ (w : Int) + (t : Int) - 2 → x j = y j) →
      (∀ j : Int, 0 ≤ j → j ≤ (w - 1 : Int) → x j = y j) →
      (∀ s : Nat, s < t → evol x s 0 = evol y s 0) →
      ∀ j : Int, -((t - 1 : Nat) : Int) ≤ j → j ≤ (w - 1 : Int) → x j = y j) := by
  have hwall : ∀ (w : Nat) (z : Nat → Bool) (t : Nat) (i : Int), i ≤ (w - 1 : Int) →
      evol (altWallAt w z) t i = decide ((i - (w - 1 : Int)) % 2 = 0) := by
    intro w z t
    induction t with
    | zero =>
      intro i hi
      simp [evol, altWallAt, hi]
    | succ t ih =>
      intro i hi
      change rule (evol (altWallAt w z) t (i - 1)) (evol (altWallAt w z) t i)
                  (evol (altWallAt w z) t (i + 1)) = decide ((i - (w - 1 : Int)) % 2 = 0)
      rw [ih (i - 1) (by omega), ih i hi]
      by_cases hiw : i = (w - 1 : Int)
      · subst hiw
        have h1 : decide (((w - 1 : Int) - 1 - (w - 1 : Int)) % 2 = 0) = false := by
          have : (w - 1 : Int) - 1 - (w - 1 : Int) = -1 := by omega
          rw [this]; decide
        have h2 : decide (((w - 1 : Int) - (w - 1 : Int)) % 2 = 0) = true := by
          have : (w - 1 : Int) - (w - 1 : Int) = 0 := by omega
          rw [this]; decide
        rw [h1, h2]
        rfl
      · rw [ih (i + 1) (by omega)]
        have hmod : (i - (w - 1 : Int)) % 2 = 0 ∨ (i - (w - 1 : Int)) % 2 = 1 := by omega
        rcases hmod with hm | hm
        · have hm1 : (i - 1 - (w - 1 : Int)) % 2 = 1 := by omega
          have hm2 : (i + 1 - (w - 1 : Int)) % 2 = 1 := by omega
          simp [rule, hm, hm1, hm2]
        · have hm1 : (i - 1 - (w - 1 : Int)) % 2 = 0 := by omega
          have hm2 : (i + 1 - (w - 1 : Int)) % 2 = 0 := by omega
          simp [rule, hm, hm1, hm2]
  refine ⟨hwall, ?_, ?_⟩
  · intro w t z1 z2 hw ht
    refine ⟨fun s j _ _ hjw => by rw [hwall w z1 s j hjw, hwall w z2 s j hjw], ?_⟩
    funext s j
    dsimp only [stripF]
    have h1 := lpIter_rule30_eq_evol s.val (altWallAt w z1) (-((t - 1 : Nat) : Int)) (t - 1 - s.val + j.val)
    have h2 := lpIter_rule30_eq_evol s.val (altWallAt w z2) (-((t - 1 : Nat) : Int)) (t - 1 - s.val + j.val)
    have hfn1 : (fun k : Nat => altWallAt w z1 (-((t - 1 : Nat) : Int) + (k : Int))) =
        (fun k : Nat => altWallAt w z1 ((k : Int) - ((t - 1 : Nat) : Int))) := by funext k; congr 1; omega
    have hfn2 : (fun k : Nat => altWallAt w z2 (-((t - 1 : Nat) : Int) + (k : Int))) =
        (fun k : Nat => altWallAt w z2 ((k : Int) - ((t - 1 : Nat) : Int))) := by funext k; congr 1; omega
    rw [hfn1] at h1; rw [hfn2] at h2
    rw [h1, h2]
    have hs : s.val < t := s.isLt
    have hj : j.val < w := j.isLt
    have hidx : -((t - 1 : Nat) : Int) + ((t - 1 - s.val + j.val : Nat) : Int) + (s.val : Int) = (j.val : Int) := by omega
    rw [hidx, hwall w z1 s.val (j.val : Int) (by omega), hwall w z2 s.val (j.val : Int) (by omega)]
  · intro w t x y hw ht heast hbase hcol0
    have hneg : ∀ (d : Nat), d < t →
        ∀ j : Int, -(d : Int) ≤ j → j ≤ (w : Int) + (t : Int) - 2 → x j = y j := by
      intro d
      induction d with
      | zero =>
        intro _ j hj1 hj2
        by_cases hjw : j ≤ (w - 1 : Int)
        · exact hbase j (by omega) hjw
        · exact heast j (by omega) hj2
      | succ d ih =>
        intro hd j hj1 hj2
        by_cases hge : -(d : Int) ≤ j
        · exact ih (by omega) j hge hj2
        · have hj_eq : j = -((d + 1 : Nat) : Int) := by omega
          subst hj_eq
          have hright : ∀ k : Int, -(d : Int) ≤ k → k ≤ ((d + 1 : Nat) : Int) → x k = y k := by
            intro k hk1 hk2; exact ih (by omega) k hk1 (by omega)
          have hstep_eq : evol x (d + 1) 0 = evol y (d + 1) 0 := hcol0 (d + 1) hd
          cases hx : x (-((d + 1 : Nat) : Int)) <;> cases hy : y (-((d + 1 : Nat) : Int))
          · rfl
          · have hfl : evol x (d + 1) 0 = !(evol y (d + 1) 0) :=
              evol_flip_leftmost (d + 1) 0
                (fun q hq1 hq2 => hright q (by omega) (by omega))
                (by rw [show (0 : Int) - ((d + 1 : Nat) : Int) = -((d + 1 : Nat) : Int) by omega, hx, hy]; rfl)
            rw [hfl] at hstep_eq
            cases hv : evol y (d + 1) 0 <;> rw [hv] at hstep_eq <;> cases hstep_eq
          · have hfl : evol y (d + 1) 0 = !(evol x (d + 1) 0) :=
              evol_flip_leftmost (d + 1) 0
                (fun q hq1 hq2 => (hright q (by omega) (by omega)).symm)
                (by rw [show (0 : Int) - ((d + 1 : Nat) : Int) = -((d + 1 : Nat) : Int) by omega, hx, hy]; rfl)
            rw [hfl] at hstep_eq
            cases hv : evol x (d + 1) 0 <;> rw [hv] at hstep_eq <;> cases hstep_eq
          · rfl
    intro j hj1 hj2
    exact hneg (t - 1) (by omega) j hj1 (by omega)


/-! ## Section 4: Rule 30 vs Rule 180 Strip-Collapse and Exact-Count Separation -/

/-- Iterated two-preimage strip-splitting descent `Ystrip T n` on `{0, 1}^ℕ`. -/
def Ystrip (T : (Nat → Bool) → (Nat → Bool)) : Nat → (Nat → Bool) → Prop
  | 0, _ => True
  | n + 1, y =>
    Ystrip T n y ∧
    ∃ x x', Ystrip T n x ∧ Ystrip T n x' ∧ T x = y ∧ T x' = y ∧ x 0 ≠ x' 0

private def PairS0 (x x' : Nat → Bool) (j : Nat) : Prop :=
  (x j || x (j + 1)) ≠ (x' j || x' (j + 1))

private theorem pairS0_of_head_ne {x x' y : Nat → Bool}
    (hx : lpStep g30 x = y) (hx' : lpStep g30 x' = y) (hne : x 0 ≠ x' 0) :
    PairS0 x x' 1 := by
  have h0 := congrFun hx 0
  have h0' := congrFun hx' 0
  simp only [lpStep, g30, Nat.zero_add] at h0 h0'
  simp only [PairS0]
  intro heq
  rw [heq, ← h0'] at h0
  revert h0 hne
  cases x 0 <;> cases x' 0 <;> cases (x' 1 || x' 2) <;> decide

private theorem pairS0_step {x x' y : Nat → Bool}
    (hx : lpStep g30 x = y) (hx' : lpStep g30 x' = y) {j : Nat} (hS0 : PairS0 x x' j) :
    (y j = false → PairS0 x x' (j + 1)) ∧
    (y j = true → y (j + 1) = true ∧ PairS0 x x' (j + 3)) := by
  have hy : ∀ k, xor (x k) (x (k + 1) || x (k + 2)) = y k := fun k => congrFun hx k
  have hy' : ∀ k, xor (x' k) (x' (k + 1) || x' (k + 2)) = y k := fun k => congrFun hx' k
  have h_asym : ∀ (a b : Nat → Bool),
      (∀ k, xor (a k) (a (k + 1) || a (k + 2)) = y k) →
      (∀ k, xor (b k) (b (k + 1) || b (k + 2)) = y k) →
      a j = false → a (j + 1) = false → (b j || b (j + 1)) = true →
      (y j = false → PairS0 a b (j + 1)) ∧
      (y j = true → y (j + 1) = true ∧ PairS0 a b (j + 3)) := by
    intro a b ha hb ha0 ha1 hb01
    constructor
    · intro hyj
      have ha2 : a (j + 2) = false := by
        have := ha j; rw [ha0, ha1, hyj] at this; revert this; cases a (j + 2) <;> decide
      have hb01' : (b (j + 1) || b (j + 2)) = true := by
        have := hb j; rw [hyj] at this
        revert hb01 this; cases b j <;> cases b (j + 1) <;> cases b (j + 2) <;> decide
      simp [PairS0, ha1, ha2, hb01']
    · intro hyj
      have ha2 : a (j + 2) = true := by
        have := ha j; rw [ha0, ha1, hyj] at this; revert this; cases a (j + 2) <;> decide
      have hyj1 : y (j + 1) = true := by
        have := ha (j + 1); rw [ha1, ha2] at this; simp at this; exact this
      refine ⟨hyj1, ?_⟩
      have hbj := hb j
      have hbj1 := hb (j + 1)
      have hbj2 := hb (j + 2)
      have haj2 := ha (j + 2)
      rw [hyj] at hbj
      rw [hyj1] at hbj1
      rw [ha2] at haj2
      simp only [PairS0]
      revert hb01 hbj hbj1 hbj2 haj2
      cases b j <;> cases b (j + 1) <;> cases b (j + 2) <;> cases b (j + 3) <;>
        cases b (j + 4) <;> cases a (j + 3) <;> cases a (j + 4) <;> cases y (j + 2) <;> decide
  simp only [PairS0] at hS0
  cases h1 : (x j || x (j + 1))
  · have h2 : (x' j || x' (j + 1)) = true := by
      cases h2' : (x' j || x' (j + 1))
      · exfalso; exact hS0 (h1.trans h2'.symm)
      · rfl
    have hx0 : x j = false := by revert h1; cases x j <;> cases x (j + 1) <;> decide
    have hx1 : x (j + 1) = false := by revert h1; cases x j <;> cases x (j + 1) <;> decide
    exact h_asym x x' hy hy' hx0 hx1 h2
  · have h2 : (x' j || x' (j + 1)) = false := by
      cases h2' : (x' j || x' (j + 1))
      · rfl
      · exfalso; exact hS0 (h1.trans h2'.symm)
    have hx'0 : x' j = false := by revert h2; cases x' j <;> cases x' (j + 1) <;> decide
    have hx'1 : x' (j + 1) = false := by revert h2; cases x' j <;> cases x' (j + 1) <;> decide
    have := h_asym x' x hy' hy hx'0 hx'1 h1
    refine ⟨fun h => Ne.symm (this.1 h), fun h => ⟨(this.2 h).1, Ne.symm (this.2 h).2⟩⟩

private theorem y1_no_isolated_one {y : Nat → Bool} (hy : Ystrip (lpStep g30) 1 y) :
    (y 1 = true → y 2 = true) ∧
    (∀ k, 1 ≤ k → y k = false → y (k + 1) = true → y (k + 2) = true) := by
  obtain ⟨_, x, x', _, _, hx, hx', hne⟩ := hy
  have hS0_1 : PairS0 x x' 1 := pairS0_of_head_ne hx hx' hne
  have hdfa : ∀ n : Nat,
      (∃ s : Fin 3,
        (s.val = 0 → PairS0 x x' (1 + n)) ∧
        (s.val = 1 → y (1 + n) = true ∧ PairS0 x x' (1 + n + 2)) ∧
        (s.val = 2 → PairS0 x x' (1 + n + 1))) := by
    intro n
    induction n with
    | zero => exact ⟨⟨0, by omega⟩, fun _ => hS0_1, fun h => by simp at h, fun h => by simp at h⟩
    | succ n ih =>
      obtain ⟨⟨s, hs⟩, h0, h1, h2⟩ := ih
      match s with
      | 0 =>
        have hS := h0 rfl
        have hst := pairS0_step hx hx' hS
        cases hyc : y (1 + n)
        · exact ⟨⟨0, by omega⟩, fun _ => by simpa [Nat.add_assoc] using hst.1 hyc,
                 fun h => by simp at h, fun h => by simp at h⟩
        · exact ⟨⟨1, by omega⟩, fun h => by simp at h,
                 fun _ => by simpa [Nat.add_assoc] using hst.2 hyc, fun h => by simp at h⟩
      | 1 =>
        have hS := h1 rfl
        exact ⟨⟨2, by omega⟩, fun h => by simp at h, fun h => by simp at h,
               fun _ => by simpa [Nat.add_assoc] using hS.2⟩
      | 2 =>
        have hS := h2 rfl
        exact ⟨⟨0, by omega⟩, fun _ => by simpa [Nat.add_assoc] using hS,
               fun h => by simp at h, fun h => by simp at h⟩
  constructor
  · intro hy1
    exact ((pairS0_step hx hx' hS0_1).2 hy1).1
  · intro k hk hyk hyk1
    obtain ⟨⟨s, hs⟩, h0, h1, h2⟩ := hdfa (k - 1)
    have hk_eq : 1 + (k - 1) = k := by omega
    rw [hk_eq] at h0 h1 h2
    have hS_next : PairS0 x x' (k + 1) := by
      match s with
      | 0 => exact (pairS0_step hx hx' (h0 rfl)).1 hyk
      | 1 => exact absurd (h1 rfl).1 (by rw [hyk]; decide)
      | 2 => exact h2 rfl
    exact ((pairS0_step hx hx' hS_next).2 hyk1).1

private theorem y2_strip_eq_zero_tail {y : Nat → Bool} (hy : Ystrip (lpStep g30) 2 y) :
    ∀ j, 1 ≤ j → y j = false := by
  obtain ⟨_, x, x', hx1, hx'1, hx, hx', hne⟩ := hy
  have hS0_1 : PairS0 x x' 1 := pairS0_of_head_ne hx hx' hne
  have h_asym : ∀ (a b : Nat → Bool),
      Ystrip (lpStep g30) 1 a → Ystrip (lpStep g30) 1 b →
      lpStep g30 a = y → lpStep g30 b = y →
      a 1 = false → a 2 = false → (b 1 || b 2) = true →
      ∀ n : Nat,
        y (n + 1) = false ∧ a (n + 1) = false ∧ a (n + 2) = false ∧
        a (n + 3) = false ∧ (b (n + 2) || b (n + 3)) = true := by
    intro a b ha1 hb1 ha hb ha10 ha20 hb12 n
    have hstep : ∀ (k : Nat), 1 ≤ k →
        a k = false → a (k + 1) = false → (b k || b (k + 1)) = true →
        y k = false ∧ a (k + 2) = false ∧ (b (k + 1) || b (k + 2)) = true := by
      intro k hk hak hak1 hbk
      cases hyk : y k
      · have hak2 : a (k + 2) = false := by
          have := congrFun ha k; simp [lpStep, g30, hak, hak1, hyk] at this; exact this
        have hbk1 : (b (k + 1) || b (k + 2)) = true := by
          have := congrFun hb k; simp [lpStep, g30, hyk] at this
          revert hbk this; cases b k <;> cases b (k + 1) <;> cases b (k + 2) <;> decide
        exact ⟨rfl, hak2, hbk1⟩
      · have hak2 : a (k + 2) = true := by
          have := congrFun ha k; simp [lpStep, g30, hak, hak1, hyk] at this; exact this
        have hak3 : a (k + 3) = true :=
          (y1_no_isolated_one ha1).2 (k + 1) (by omega) hak1 hak2
        have hyk1 : y (k + 1) = true := by
          have := congrFun ha (k + 1)
          simp [lpStep, g30, hak1, hak2, hak3] at this; exact this
        have hyk2 : y (k + 2) = false := by
          have := congrFun ha (k + 2)
          simp [lpStep, g30, hak2, hak3] at this; exact this
        have hb0 := congrFun hb k
        have hb1' := congrFun hb (k + 1)
        have hb2' := congrFun hb (k + 2)
        simp only [lpStep, g30, hyk, hyk1, hyk2] at hb0 hb1' hb2'
        have hb_iso : b k = false ∧ b (k + 1) = true ∧ b (k + 2) = false := by
          revert hbk hb0 hb1' hb2'
          cases b k <;> cases b (k + 1) <;> cases b (k + 2) <;>
            cases b (k + 3) <;> cases b (k + 4) <;> decide
        have hbt : b (k + 2) = true :=
          (y1_no_isolated_one hb1).2 k hk hb_iso.1 hb_iso.2.1
        rw [hb_iso.2.2] at hbt; contradiction
    induction n with
    | zero =>
      obtain ⟨hy1, ha3, hb23⟩ := hstep 1 (by omega) ha10 ha20 hb12
      exact ⟨hy1, ha10, ha20, ha3, hb23⟩
    | succ n ih =>
      obtain ⟨_, _, han2, han3, hbn23⟩ := ih
      obtain ⟨hyn2, han4, hbn34⟩ := hstep (n + 2) (by omega) han2 han3 hbn23
      exact ⟨hyn2, han2, han3, han4, hbn34⟩
  intro j hj
  have hj_eq : j = (j - 1) + 1 := by omega
  rw [hj_eq]
  simp only [PairS0] at hS0_1
  cases h1 : (x 1 || x 2)
  · have h2 : (x' 1 || x' 2) = true := by
      cases h2' : (x' 1 || x' 2)
      · exfalso; exact hS0_1 (h1.trans h2'.symm)
      · rfl
    have hx10 : x 1 = false := by revert h1; cases x 1 <;> cases x 2 <;> decide
    have hx20 : x 2 = false := by revert h1; cases x 1 <;> cases x 2 <;> decide
    exact (h_asym x x' hx1 hx'1 hx hx' hx10 hx20 h2 (j - 1)).1
  · have h2 : (x' 1 || x' 2) = false := by
      cases h2' : (x' 1 || x' 2)
      · rfl
      · exfalso; exact hS0_1 (h1.trans h2'.symm)
    have hx'10 : x' 1 = false := by revert h2; cases x' 1 <;> cases x' 2 <;> decide
    have hx'20 : x' 2 = false := by revert h2; cases x' 1 <;> cases x' 2 <;> decide
    exact (h_asym x' x hx'1 hx1 hx' hx hx'10 hx'20 h1 (j - 1)).1

private theorem y3_strip_empty (y : Nat → Bool) : ¬ Ystrip (lpStep g30) 3 y := by
  rintro ⟨_, x, x', hx2, hx'2, hx, hx', hne⟩
  have hx1 := y2_strip_eq_zero_tail hx2 1 (by omega)
  have hx2' := y2_strip_eq_zero_tail hx2 2 (by omega)
  have hx'1 := y2_strip_eq_zero_tail hx'2 1 (by omega)
  have hx'2' := y2_strip_eq_zero_tail hx'2 2 (by omega)
  have h0 := congrFun hx 0
  have h0' := congrFun hx' 0
  simp only [lpStep, g30, Nat.zero_add, hx1, hx2', hx'1, hx'2'] at h0 h0'
  simp only [Bool.or_self, Bool.xor_false] at h0 h0'
  exact hne (h0.trans h0'.symm)

/-- Exact count of `(2 * t - 1)`-bit rows whose light-speed Rule 180 column-0 strip of length `t`
is all `false`. -/
def cnt0_180 (t : Nat) : Nat :=
  countCfg (2 * t - 1)
    (fun f => (List.finRange t).all (fun s => !(Nat.repeat (lpStep rule180Right) s.val (extendCfg f) 0)))

private theorem zeroStrip180_iff (t : Nat) (x : Nat → Bool) :
    ((List.finRange t).all (fun s => !(Nat.repeat (lpStep rule180Right) s.val x 0))) = true ↔
    ∀ s, s < t → Nat.repeat (lpStep rule180Right) s x 0 = false := by
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.not_eq_true']
  exact ⟨fun h s hs => h ⟨s, hs⟩, fun h s => h s.val s.isLt⟩

private theorem r180_ones_front_step (d : Nat) (z : Nat → Bool)
    (hz0 : z 0 = false) (hz1 : ∀ j, 1 ≤ j → j ≤ 2 * d + 1 → z j = true) :
    Nat.repeat (lpStep rule180Right) (d + 1) z 0 = !(z (2 * d + 2)) := by
  induction d generalizing z with
  | zero =>
    have h1 := hz1 1 (by omega) (by omega)
    simp [Nat.repeat, lpStep, rule180Right, hz0, h1]
  | succ d ih =>
    rw [← lpIter_step_comm]
    have hz'0 : lpStep rule180Right z 0 = false := by
      have h1 := hz1 1 (by omega) (by omega)
      have h2 := hz1 2 (by omega) (by omega)
      simp [lpStep, rule180Right, hz0, h1, h2]
    have hz'1 : ∀ j, 1 ≤ j → j ≤ 2 * d + 1 → lpStep rule180Right z j = true := by
      intro j hj1 hj2
      have h0 := hz1 j (by omega) (by omega)
      have h1 := hz1 (j + 1) (by omega) (by omega)
      have h2 := hz1 (j + 2) (by omega) (by omega)
      simp [lpStep, rule180Right, h0, h1, h2]
    have hres := ih (lpStep rule180Right z) hz'0 hz'1
    have hlast : lpStep rule180Right z (2 * d + 2) = z (2 * (d + 1) + 2) := by
      have h0 := hz1 (2 * d + 2) (by omega) (by omega)
      have h1 := hz1 (2 * d + 3) (by omega) (by omega)
      simp only [lpStep, rule180Right, h0, h1, show 2 * (d + 1) + 2 = 2 * d + 2 + 2 by omega]
      cases z (2 * d + 2 + 2) <;> rfl
    rw [hlast] at hres
    exact hres

private theorem r180_unique_x0_true {t : Nat} {x : Nat → Bool}
    (hx0 : x 0 = true) (hstrip : ∀ s, s < t → Nat.repeat (lpStep rule180Right) (s + 1) x 0 = false) :
    ∀ k, k < t → x (2 * k + 1) = true ∧ x (2 * k + 2) = false := by
  have hstrong : ∀ k, k < t → ∀ i, i ≤ k → x (2 * i + 1) = true ∧ x (2 * i + 2) = false := by
    intro k
    induction k with
    | zero =>
      intro ht i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 := hstrip 0 ht
      simp only [Nat.repeat, lpStep, rule180Right, hx0] at h0
      revert h0; cases x 1 <;> cases x 2 <;> decide
    | succ d ih =>
      intro hdt i hi
      by_cases hil : i ≤ d
      · exact ih (by omega) i hil
      · have hid : i = d + 1 := by omega
        subst hid
        have hprev := ih (by omega)
        let y := lpStep rule180Right x
        have hy0 : y 0 = false := hstrip 0 (by omega)
        have hy1 : ∀ j, 1 ≤ j → j ≤ 2 * d + 1 → y j = true := by
          intro j hj1 hj2
          by_cases hpar : j % 2 = 1
          · have hq : j / 2 ≤ d := by omega
            have hj_eq : j = 2 * (j / 2) + 1 := by omega
            have ⟨h1, h2⟩ := hprev (j / 2) hq
            have hj1_eq : j + 1 = 2 * (j / 2) + 2 := by omega
            simp only [y, lpStep, rule180Right]
            rw [hj_eq, h1, ← hj_eq, hj1_eq, h2]
            rfl
          · have hq : j / 2 - 1 ≤ d := by omega
            have hq2 : j / 2 ≤ d := by omega
            have hj_eq : j = 2 * (j / 2 - 1) + 2 := by omega
            have hj1_eq : j + 1 = 2 * (j / 2) + 1 := by omega
            have hj2_eq : j + 2 = 2 * (j / 2) + 2 := by omega
            have h0 := (hprev (j / 2 - 1) hq).2
            have ⟨h1, h2⟩ := hprev (j / 2) hq2
            simp only [y, lpStep, rule180Right]
            rw [hj_eq, h0, ← hj_eq, hj1_eq, h1, hj2_eq, h2]
            rfl
        have hfront := r180_ones_front_step d y hy0 hy1
        have hs := hstrip (d + 1) hdt
        rw [← lpIter_step_comm] at hs
        change Nat.repeat (lpStep rule180Right) (d + 1) y 0 = false at hs
        rw [hfront] at hs
        have hy_end : y (2 * d + 2) = true := by
          revert hs; cases y (2 * d + 2) <;> decide
        have hxd : x (2 * d + 2) = false := (hprev d (Nat.le_refl d)).2
        simp only [y, lpStep, rule180Right, hxd] at hy_end
        have hgoal : x (2 * d + 3) = true ∧ x (2 * d + 4) = false := by
          revert hy_end; cases x (2 * d + 3) <;> cases x (2 * d + 4) <;> decide
        simpa [show 2 * (d + 1) + 1 = 2 * d + 3 by omega,
               show 2 * (d + 1) + 2 = 2 * d + 4 by omega] using hgoal
  intro k hk
  exact hstrong k hk k (Nat.le_refl k)

private def r180AltCfg (t : Nat) : Fin (2 * t + 1) → Bool :=
  fun i => if i.val = 0 then true else decide (i.val % 2 = 1)

private theorem r180AltCfg_strip (t : Nat) (ht : 1 ≤ t) :
    ((List.finRange t).all (fun s => !(Nat.repeat (lpStep rule180Right) s.val (lpStep rule180Right (extendCfg (r180AltCfg t))) 0))) = true := by
  rw [zeroStrip180_iff]
  intro s hs
  have hy0 : lpStep rule180Right (extendCfg (r180AltCfg t)) 0 = false := by
    have h0 : extendCfg (r180AltCfg t) 0 = true := by simp [extendCfg, r180AltCfg]
    have h1 : extendCfg (r180AltCfg t) 1 = true := by
      have : 1 < 2 * t + 1 := by omega
      simp [extendCfg, r180AltCfg, this]
    have h2 : extendCfg (r180AltCfg t) 2 = false := by
      have : 2 < 2 * t + 1 := by omega
      simp [extendCfg, r180AltCfg, this]
    simp [lpStep, rule180Right, h0, h1, h2]
  cases s with
  | zero => exact hy0
  | succ d =>
    have hy1 : ∀ j, 1 ≤ j → j ≤ 2 * d + 2 → lpStep rule180Right (extendCfg (r180AltCfg t)) j = true := by
      intro j hj1 hj2
      have hjlt : j < 2 * t + 1 := by omega
      have hj1lt : j + 1 < 2 * t + 1 := by omega
      have hj2lt : j + 2 < 2 * t + 1 := by omega
      simp only [lpStep, rule180Right, extendCfg, hjlt, hj1lt, hj2lt, ↓reduceDIte, r180AltCfg]
      have hne0 : j ≠ 0 := by omega
      have hne1 : j + 1 ≠ 0 := by omega
      have hne2 : j + 2 ≠ 0 := by omega
      simp only [hne0, hne1, hne2, ↓reduceIte]
      by_cases hp : j % 2 = 1
      · have hp1 : (j + 1) % 2 = 0 := by omega
        have hp2 : (j + 2) % 2 = 1 := by omega
        simp [hp, hp1, hp2]
      · have hp0 : j % 2 = 0 := by omega
        have hp1 : (j + 1) % 2 = 1 := by omega
        have hp2 : (j + 2) % 2 = 0 := by omega
        simp [hp0, hp1, hp2]
    have hfront := r180_ones_front_step d (lpStep rule180Right (extendCfg (r180AltCfg t))) hy0
      (fun j hj1 hj2 => hy1 j hj1 (by omega))
    rw [hfront, hy1 (2 * d + 2) (by omega) (Nat.le_refl _)]
    rfl

private theorem lpStep_four_to_one (g : Bool → Bool → Bool) (M : Nat) (P : (Fin M → Bool) → Bool) :
    countCfg (M + 2) (fun f => P (fun j => lpStep g (extendCfg f) j.val)) = 4 * countCfg M P := by
  induction M with
  | zero =>
    have hconst : ∀ f : Fin 2 → Bool,
        P (fun j => lpStep g (extendCfg f) j.val) = P (fun i => Fin.elim0 i) := by
      intro f; congr 1; funext i; exact Fin.elim0 i
    rw [countCfg_congr _ _ hconst]
    simp only [countCfg]
    cases P (fun i => Fin.elim0 i) <;> rfl
  | succ M ih =>
    have hstep_tail : ∀ b (f : Fin (M + 2) → Bool) (j : Fin M),
        lpStep g (extendCfg (consCfg b f)) (j.val + 1) = lpStep g (extendCfg f) j.val := by
      intro b f j
      simp only [lpStep, extendCfg_cons_succ]
    have hstep_head : ∀ b (f : Fin (M + 2) → Bool),
        lpStep g (extendCfg (consCfg b f)) 0 =
          xor b (g (extendCfg f 0) (extendCfg f 1)) := by
      intro b f
      simp only [lpStep, extendCfg_cons_zero, extendCfg_cons_succ]
    change countCfg (M + 2) (fun f => P (fun j => lpStep g (extendCfg (consCfg false f)) j.val)) +
           countCfg (M + 2) (fun f => P (fun j => lpStep g (extendCfg (consCfg true f)) j.val)) =
           4 * (countCfg M (fun f => P (consCfg false f)) + countCfg M (fun f => P (consCfg true f)))
    let stepTail : (Fin (M + 2) → Bool) → (Fin M → Bool) :=
      fun f j => lpStep g (extendCfg f) j.val
    have hsum_eq : ∀ (K : Nat) (A B C D : (Fin K → Bool) → Bool),
        (∀ f, (if A f then 1 else 0) + (if B f then 1 else 0) =
              (if C f then 1 else 0) + (if D f then 1 else 0)) →
        countCfg K A + countCfg K B = countCfg K C + countCfg K D := by
      intro K
      induction K with
      | zero =>
        intro A B C D h
        simp only [countCfg]
        exact h (fun i => Fin.elim0 i)
      | succ K ihK =>
        intro A B C D h
        simp only [countCfg]
        have h1 := ihK (fun f => A (consCfg false f)) (fun f => B (consCfg false f))
                       (fun f => C (consCfg false f)) (fun f => D (consCfg false f))
                       (fun f => h (consCfg false f))
        have h2 := ihK (fun f => A (consCfg true f)) (fun f => B (consCfg true f))
                       (fun f => C (consCfg true f)) (fun f => D (consCfg true f))
                       (fun f => h (consCfg true f))
        omega
    have hpair := hsum_eq (M + 2)
      (fun f => P (fun j => lpStep g (extendCfg (consCfg false f)) j.val))
      (fun f => P (fun j => lpStep g (extendCfg (consCfg true f)) j.val))
      (fun f => P (consCfg false (stepTail f)))
      (fun f => P (consCfg true (stepTail f)))
      (by
        intro f
        have hfn : ∀ b, (fun j : Fin (M + 1) => lpStep g (extendCfg (consCfg b f)) j.val) =
            consCfg (xor b (g (extendCfg f 0) (extendCfg f 1))) (stepTail f) := by
          intro b; funext ⟨j, hj⟩
          cases j with
          | zero => exact hstep_head b f
          | succ j => exact hstep_tail b f ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        rw [hfn false, hfn true]
        cases g (extendCfg f 0) (extendCfg f 1) <;> simp [Nat.add_comm])
    rw [hpair, ih (fun f => P (consCfg false f)), ih (fun f => P (consCfg true f))]
    omega

private theorem rule180_cnt0_recurrence (t : Nat) (ht : 1 ≤ t) :
    cnt0_180 (t + 1) + 1 = 4 * cnt0_180 t := by
  let isZ : Nat → (Nat → Bool) → Bool :=
    fun k x => (List.finRange k).all (fun s => !(Nat.repeat (lpStep rule180Right) s.val x 0))
  have h1 : countCfg ((2 * t - 1) + 2) (fun f => isZ t (lpStep rule180Right (extendCfg f))) =
      4 * cnt0_180 t := by
    have hcongr : ∀ f : Fin ((2 * t - 1) + 2) → Bool,
        isZ t (lpStep rule180Right (extendCfg f)) =
        isZ t (extendCfg (fun j : Fin (2 * t - 1) => lpStep rule180Right (extendCfg f) j.val)) := by
      intro f
      have heq : ∀ s, s < t →
          Nat.repeat (lpStep rule180Right) s (lpStep rule180Right (extendCfg f)) 0 =
          Nat.repeat (lpStep rule180Right) s (extendCfg (fun j : Fin (2 * t - 1) => lpStep rule180Right (extendCfg f) j.val)) 0 := by
        intro s hs
        apply lpIter_congr_cone
        intro i _ hi2
        have hilt : i < 2 * t - 1 := by omega
        simp [extendCfg, hilt]
      apply Bool.eq_iff_iff.mpr
      dsimp only [isZ]
      rw [zeroStrip180_iff, zeroStrip180_iff]
      constructor
      · intro h s hs; rw [← heq s hs]; exact h s hs
      · intro h s hs; rw [heq s hs]; exact h s hs
    rw [countCfg_congr _ _ hcongr]
    exact lpStep_four_to_one rule180Right (2 * t - 1) (fun f => isZ t (extendCfg f))
  have hlen2 : (2 * t - 1) + 2 = 2 * t + 1 := by omega
  have hisZ_succ : ∀ x : Nat → Bool,
      isZ (t + 1) x = (!(x 0) && isZ t (lpStep rule180Right x)) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    dsimp only [isZ]
    rw [Bool.and_eq_true, Bool.not_eq_true', zeroStrip180_iff, zeroStrip180_iff]
    constructor
    · intro h
      refine ⟨h 0 (by omega), fun s hs => ?_⟩
      rw [lpIter_step_comm]
      exact h (s + 1) (by omega)
    · rintro ⟨h0, hrest⟩ s hs
      cases s with
      | zero => exact h0
      | succ s =>
        rw [← lpIter_step_comm]
        exact hrest s (by omega)
  have hsplit :
      countCfg (2 * t + 1) (fun f => isZ t (lpStep rule180Right (extendCfg f))) =
      countCfg (2 * t + 1) (fun f => isZ (t + 1) (extendCfg f)) +
      countCfg (2 * t + 1) (fun f => extendCfg f 0 && isZ t (lpStep rule180Right (extendCfg f))) := by
    rw [← countCfg_add]
    · apply countCfg_congr
      intro f
      rw [hisZ_succ]
      cases extendCfg f 0 <;> cases isZ t (lpStep rule180Right (extendCfg f)) <;> rfl
    · intro f
      rw [hisZ_succ]
      cases extendCfg f 0 <;> cases isZ t (lpStep rule180Right (extendCfg f)) <;> rfl
  have huniq_one :
      countCfg (2 * t + 1) (fun f => extendCfg f 0 && isZ t (lpStep rule180Right (extendCfg f))) = 1 := by
    apply countCfg_unique _ (r180AltCfg t)
    · have h0 : extendCfg (r180AltCfg t) 0 = true := by simp [extendCfg, r180AltCfg]
      dsimp only [isZ]
      rw [h0, r180AltCfg_strip t ht]; rfl
    · intro f hf
      simp only [Bool.and_eq_true] at hf
      have hstr := (zeroStrip180_iff t (lpStep rule180Right (extendCfg f))).mp hf.2
      have hstr' : ∀ s, s < t → Nat.repeat (lpStep rule180Right) (s + 1) (extendCfg f) 0 = false := by
        intro s hs; rw [← lpIter_step_comm]; exact hstr s hs
      have hforced := r180_unique_x0_true hf.1 hstr'
      funext ⟨i, hi⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hfx := hf.1
        simp only [extendCfg, hi, ↓reduceDIte] at hfx
        simp only [r180AltCfg, ↓reduceIte]
        exact hfx
      · by_cases hpar : i % 2 = 1
        · have hk : i / 2 < t := by omega
          have hi_eq : i = 2 * (i / 2) + 1 := by omega
          have hval := (hforced (i / 2) hk).1
          rw [← hi_eq] at hval
          simp only [extendCfg, hi, ↓reduceDIte] at hval
          simp [r180AltCfg, hi0, hpar, hval]
        · have hk : i / 2 - 1 < t := by omega
          have hi_eq : i = 2 * (i / 2 - 1) + 2 := by omega
          have hval := (hforced (i / 2 - 1) hk).2
          rw [← hi_eq] at hval
          simp only [extendCfg, hi, ↓reduceDIte] at hval
          simp [r180AltCfg, hi0, hpar, hval]
  have hcnt_eq : cnt0_180 (t + 1) = countCfg (2 * t + 1) (fun f => isZ (t + 1) (extendCfg f)) := by
    have hEq : ∀ n, n = 2 * t + 1 →
        countCfg n (fun f => isZ (t + 1) (extendCfg f)) =
        countCfg (2 * t + 1) (fun f => isZ (t + 1) (extendCfg f)) := by
      rintro _ rfl; rfl
    exact hEq (2 * (t + 1) - 1) (by omega)
  have h1' : countCfg (2 * t + 1) (fun f => isZ t (lpStep rule180Right (extendCfg f))) = 4 * cnt0_180 t := by
    rw [← hlen2]; exact h1
  omega

private theorem rule180_zero_atom_exact (t : Nat) (ht : 1 ≤ t) :
    6 * cnt0_180 t = 4 ^ t + 2 ∧
    3 * cnt0_180 t = 2 ^ (2 * t - 1) + 1 := by
  have h6 : 6 * cnt0_180 t = 4 ^ t + 2 := by
    induction t with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        have hbase : cnt0_180 1 = 1 := rfl
        rw [hbase]
      | succ m =>
        have hm := ih (by omega)
        have hrec := rule180_cnt0_recurrence (m + 1) (by omega)
        have hpow : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
  have h4 : ∀ n : Nat, 4 ^ n = 2 ^ (2 * n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.pow_succ, ih, show 2 * (n + 1) = 2 * n + 2 by omega, Nat.pow_add]
  have h2pow : 2 * 2 ^ (2 * t - 1) = 4 ^ t := by
    have h2t : (2 * t - 1) + 1 = 2 * t := by omega
    calc
      2 * 2 ^ (2 * t - 1) = 2 ^ (2 * t - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ ((2 * t - 1) + 1) := (Nat.pow_succ 2 (2 * t - 1)).symm
      _ = 2 ^ (2 * t) := by rw [h2t]
      _ = 4 ^ t := (h4 t).symm
  exact ⟨h6, by omega⟩

/-- Three-symbol eastern alphabet of Rule 180: `s0` (`b = 0`), `sA` (`b = 1, x_2 = 1`),
`sB` (`b = 1, x_2 = 0`). -/
inductive Sym180 where
  | s0 : Sym180
  | sA : Sym180
  | sB : Sym180
  deriving DecidableEq

/-- Eastern half-plane evolution of Rule 180 (`Rule30QuadraticLeftPermutive.rule180`) driven at
column `1` by `b : Nat → Bool` from initial eastern tail `r : Nat → Bool` at columns `j + 2`. -/
def east180Evol (b r : Nat → Bool) : Nat → Nat → Bool
  | 0, j => r j
  | s + 1, 0 => rule180 (b s) (east180Evol b r s 0) (east180Evol b r s 1)
  | s + 1, k + 1 =>
    rule180 (east180Evol b r s k) (east180Evol b r s (k + 1)) (east180Evol b r s (k + 2))

/-- Symbol emitted at tick `s` by `(b, r)` in the Rule 180 eastern half-plane. -/
def symAt180 (b r : Nat → Bool) (s : Nat) : Sym180 :=
  if b s = false then .s0
  else if east180Evol b r s 0 = true then .sA
  else .sB

/-- Product set of length-`m` words over `Sym180` alternating between `{s0, sA}` and `{sA, sB}` from
the right end `m - 1`. -/
def inProd180 (m : Nat) (u : Nat → Sym180) : Prop :=
  ∀ s, s < m →
    if (m - 1 - s) % 2 = 0 then (u s = .s0 ∨ u s = .sA)
    else (u s = .sA ∨ u s = .sB)

/-- Branching language `inBranch180 m`: words `u` of length `m` realizing both `false` and `true`
at site `2` at tick `m`. -/
def inBranch180 (m : Nat) (u : Nat → Sym180) : Prop :=
  (∃ b r : Nat → Bool, (∀ s, s < m → symAt180 b r s = u s) ∧ east180Evol b r m 0 = false) ∧
  (∃ b r : Nat → Bool, (∀ s, s < m → symAt180 b r s = u s) ∧ east180Evol b r m 0 = true)

/-- Numerical recurrence `cardL180 0 = 1`, `cardL180 (m + 1) = 2 * cardL180 m + 2 ^ m`. -/
def cardL180 : Nat → Nat
  | 0 => 1
  | m + 1 => 2 * cardL180 m + 2 ^ m

private def cell180 (b r : Nat → Bool) (s j : Nat) : Bool :=
  if j = 1 then b s else east180Evol b r s (j - 2)

private def leadOnesAux (f : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, j => if f j = true then 1 + leadOnesAux f fuel (j + 1) else 0

private def leadPar (f : Nat → Bool) (fuel j : Nat) : Bool :=
  decide (leadOnesAux f fuel j % 2 = 1)

private theorem leadOnesAux_false (f : Nat → Bool) (fuel j : Nat) (h : f j = false) :
    leadOnesAux f fuel j = 0 := by
  cases fuel <;> simp [leadOnesAux, h]

private theorem leadOnesAux_zero_bound (f : Nat → Bool) :
    ∀ (fuel1 fuel2 j Z : Nat), j ≤ Z → Z < j + fuel1 → Z < j + fuel2 → f Z = false →
      leadOnesAux f fuel1 j = leadOnesAux f fuel2 j
  | 0, _, _, _, _, h1, _, _ => by omega
  | _, 0, _, _, _, _, h2, _ => by omega
  | fuel1 + 1, fuel2 + 1, j, Z, hjZ, h1, h2, hZ => by
    dsimp [leadOnesAux]
    cases hfj : f j
    · rfl
    · have hjlt : j < Z := by
        by_cases heq : j = Z
        · subst heq; rw [hZ] at hfj; cases hfj
        · omega
      simp only [↓reduceIte]
      congr 1
      exact leadOnesAux_zero_bound f fuel1 fuel2 (j + 1) Z (by omega) (by omega) (by omega) hZ

private theorem lemma_180_parity (x y : Nat → Bool)
    (hstep : ∀ k, 1 ≤ k → y k = xor (x (k - 1)) (x k && !x (k + 1)))
    (fuel j Z Z' : Nat) (hjZ : j ≤ Z) (hZ : x Z = false) (hZf : Z < j + fuel)
    (hjZ' : j + 1 ≤ Z') (hZ' : y Z' = false) (hZ'f : Z' < j + 1 + fuel) :
    leadPar y fuel (j + 1) = leadPar x fuel j := by
  have hzero_even : ∀ (d : Nat) (k : Nat),
      k + 1 ≤ Z' → Z' - (k + 1) ≤ d → x k = false → Z' < k + 1 + fuel →
      leadOnesAux y fuel (k + 1) % 2 = 0 := by
    intro d
    induction d with
    | zero =>
      intro k hkZ' hle _ _
      have heq : k + 1 = Z' := by omega
      rw [heq, leadOnesAux_false y fuel Z' hZ']
    | succ d ih =>
      intro k hkZ' hle hxk hkf
      cases hfuel : fuel with
      | zero => omega
      | succ f1 =>
        dsimp [leadOnesAux]
        cases hy1 : y (k + 1)
        · rfl
        · have hs1 := hstep (k + 1) (by omega)
          rw [Nat.add_sub_cancel, hxk, hy1] at hs1
          have hx1 : x (k + 1) = true := by
            cases h : x (k + 1) <;> rw [h] at hs1 <;> first | rfl | cases hs1
          have hx2 : x (k + 2) = false := by
            cases h : x (k + 2) <;> rw [hx1, h] at hs1 <;> first | rfl | cases hs1
          have hy2 : y (k + 2) = true := by
            have hs2 := hstep (k + 2) (by omega)
            rw [show k + 2 - 1 = k + 1 by omega, hx1, hx2] at hs2
            exact hs2
          have hltZ' : k + 2 < Z' := by
            by_cases h1 : k + 1 = Z'
            · subst h1; rw [hZ'] at hy1; cases hy1
            · by_cases h2 : k + 2 = Z'
              · subst h2; rw [hZ'] at hy2; cases hy2
              · omega
          cases f1 with
          | zero => omega
          | succ f2 =>
            dsimp [leadOnesAux]
            simp only [hy2, ↓reduceIte]
            rw [hfuel] at hkf
            have heq_f : leadOnesAux y f2 (k + 3) = leadOnesAux y (f2 + 2) (k + 3) :=
              leadOnesAux_zero_bound y f2 (f2 + 2) (k + 3) Z' (by omega) (by omega) (by omega) hZ'
            have hrec := ih (k + 2) (by omega) (by omega) hx2 (by rw [hfuel]; omega)
            rw [hfuel, show k + 2 + 1 = k + 3 by omega, show f2 + 1 + 1 = f2 + 2 by omega] at hrec
            rw [show k + 1 + 1 + 1 = k + 3 by omega, heq_f]
            omega
  have hmain : ∀ (R : Nat) (k : Nat),
      leadOnesAux x fuel k = R → k ≤ Z → Z < k + fuel →
      k + 1 ≤ Z' → Z' < k + 1 + fuel →
      leadPar y fuel (k + 1) = leadPar x fuel k := by
    intro R
    induction R using Nat.strongRecOn with
    | ind R ih =>
      intro k hR hkZ hkf hkZ' hk'f
      dsimp [leadPar]
      rw [hR]
      cases R with
      | zero =>
        have hxk : x k = false := by
          cases hfuel : fuel with
          | zero => omega
          | succ f1 =>
            rw [hfuel] at hR; dsimp [leadOnesAux] at hR
            cases hx : x k
            · rfl
            · simp [hx] at hR
        rw [hzero_even (Z' - (k + 1)) k hkZ' (Nat.le_refl _) hxk hk'f]
      | succ R1 =>
        cases R1 with
        | zero =>
          cases hfuel : fuel with
          | zero => omega
          | succ f1 =>
            rw [hfuel] at hR; dsimp [leadOnesAux] at hR
            have hxk : x k = true := by cases hx : x k <;> simp [hx] at hR; rfl
            have hR0 : leadOnesAux x f1 (k + 1) = 0 := by simp [hxk] at hR; exact hR
            have hxk1 : x (k + 1) = false := by
              cases f1 with
              | zero =>
                have hklt : k < Z := by
                  by_cases heq : k = Z
                  · subst heq; rw [hZ] at hxk; cases hxk
                  · omega
                rw [hfuel] at hkf; omega
              | succ f2 =>
                dsimp [leadOnesAux] at hR0
                cases hx1 : x (k + 1)
                · rfl
                · simp [hx1] at hR0
            have hy1 : y (k + 1) = true := by
              have hs := hstep (k + 1) (by omega)
              rw [Nat.add_sub_cancel, hxk, hxk1] at hs; exact hs
            have hltZ' : k + 1 < Z' := by
              by_cases heq : k + 1 = Z'
              · subst heq; rw [hZ'] at hy1; cases hy1
              · omega
            dsimp [leadOnesAux]
            simp only [hy1, ↓reduceIte]
            rw [hfuel] at hk'f
            have heq_f : leadOnesAux y f1 (k + 2) = leadOnesAux y (f1 + 1) (k + 2) :=
              leadOnesAux_zero_bound y f1 (f1 + 1) (k + 2) Z' (by omega) (by omega) (by omega) hZ'
            have hev := hzero_even (Z' - (k + 2)) (k + 1) (by omega) (Nat.le_refl _) hxk1 (by rw [hfuel]; omega)
            rw [hfuel, show k + 1 + 1 = k + 2 by omega] at hev
            rw [show k + 1 + 1 = k + 2 by omega, heq_f]
            have hodd1 : (1 + leadOnesAux y (f1 + 1) (k + 2)) % 2 = 1 := by omega
            rw [hodd1]; rfl
        | succ R2 =>
          cases hfuel : fuel with
          | zero => omega
          | succ f1 =>
            cases f1 with
            | zero =>
              rw [hfuel] at hR; dsimp [leadOnesAux] at hR
              cases hx : x k <;> rw [hx] at hR <;> simp at hR
            | succ f2 =>
              rw [hfuel] at hR; dsimp [leadOnesAux] at hR
              have hxk : x k = true := by cases hx : x k <;> simp [hx] at hR; rfl
              simp only [hxk, ↓reduceIte] at hR
              have hxk1 : x (k + 1) = true := by cases hx : x (k + 1) <;> simp [hx] at hR; rfl
              simp only [hxk1, ↓reduceIte] at hR
              cases R2 with
              | zero =>
                rw [show k + 1 + 1 = k + 2 by omega] at hR
                have hR0 : leadOnesAux x f2 (k + 2) = 0 := by omega
                have hxk2 : x (k + 2) = false := by
                  cases f2 with
                  | zero =>
                    have h1 : k ≠ Z := by intro heq; subst heq; rw [hZ] at hxk; cases hxk
                    have h2 : k + 1 ≠ Z := by intro heq; subst heq; rw [hZ] at hxk1; cases hxk1
                    rw [hfuel] at hkf; omega
                  | succ f3 =>
                    dsimp [leadOnesAux] at hR0
                    cases hx2 : x (k + 2)
                    · rfl
                    · simp [hx2] at hR0
                have hy1 : y (k + 1) = false := by
                  have hs := hstep (k + 1) (by omega)
                  rw [Nat.add_sub_cancel, hxk, hxk1, hxk2] at hs; exact hs
                rw [leadOnesAux_false y (f2 + 2) (k + 1) hy1]
              | succ R3 =>
                have hxk2 : x (k + 2) = true := by
                  cases f2 with
                  | zero => simp [leadOnesAux] at hR
                  | succ f3 =>
                    dsimp [leadOnesAux] at hR
                    cases hx2 : x (k + 2)
                    · simp [hx2] at hR
                    · rfl
                have hy1 : y (k + 1) = true := by
                  have hs := hstep (k + 1) (by omega)
                  rw [Nat.add_sub_cancel, hxk, hxk1, hxk2] at hs; exact hs
                have hltZ' : k + 1 < Z' := by
                  by_cases heq : k + 1 = Z'
                  · subst heq; rw [hZ'] at hy1; cases hy1
                  · omega
                have hltZ : k + 1 ≤ Z := by
                  by_cases heq : k = Z
                  · subst heq; rw [hZ] at hxk; cases hxk
                  · omega
                rw [hfuel] at hkf hk'f
                have hRk1 : leadOnesAux x (f2 + 2) (k + 1) = R3 + 2 := by
                  have h1 : leadOnesAux x (f2 + 1) (k + 1) = R3 + 2 := by
                    dsimp [leadOnesAux]; simp only [hxk1, ↓reduceIte]; omega
                  rw [← h1]
                  exact leadOnesAux_zero_bound x (f2 + 2) (f2 + 1) (k + 1) Z hltZ (by omega) (by omega) hZ
                have hrec := ih (R3 + 2) (by omega) (k + 1) (by rw [hfuel]; exact hRk1)
                  hltZ (by rw [hfuel]; omega) (by omega) (by rw [hfuel]; omega)
                dsimp [leadPar] at hrec
                rw [hfuel, hRk1, show k + 1 + 1 = k + 2 by omega] at hrec
                rw [leadOnesAux.eq_2]
                simp only [hy1, ↓reduceIte]
                have heq_f : leadOnesAux y (f2 + 1) (k + 2) = leadOnesAux y (f2 + 2) (k + 2) :=
                  leadOnesAux_zero_bound y (f2 + 1) (f2 + 2) (k + 2) Z' (by omega) (by omega) (by omega) hZ'
                rw [show k + 1 + 1 = k + 2 by omega, heq_f]
                have hmod_eq : leadOnesAux y (f2 + 2) (k + 2) % 2 = (R3 + 2) % 2 := by
                  have h1 : leadOnesAux y (f2 + 2) (k + 2) % 2 = 0 ∨ leadOnesAux y (f2 + 2) (k + 2) % 2 = 1 := by omega
                  have h2 : (R3 + 2) % 2 = 0 ∨ (R3 + 2) % 2 = 1 := by omega
                  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
                have hpar_eq : (1 + leadOnesAux y (f2 + 2) (k + 2)) % 2 = (R3 + 3) % 2 := by omega
                rw [hpar_eq]
  exact hmain (leadOnesAux x fuel j) j rfl hjZ hZf hjZ' hZ'f

private theorem east180Evol_lightcone (b1 b2 r1 r2 : Nat → Bool) :
    ∀ (s M : Nat),
      (∀ t, t < s → b1 t = b2 t) →
      (∀ j, j ≤ M + s → r1 j = r2 j) →
      ∀ j, j ≤ M → east180Evol b1 r1 s j = east180Evol b2 r2 s j
  | 0, _, _, hr, j, hj => hr j (by omega)
  | s + 1, M, hb, hr, j, hj => by
    cases j with
    | zero =>
      dsimp [east180Evol]
      rw [hb s (by omega),
          east180Evol_lightcone b1 b2 r1 r2 s (M + 1) (fun t ht => hb t (by omega)) (fun k hk => hr k (by omega)) 0 (by omega),
          east180Evol_lightcone b1 b2 r1 r2 s (M + 1) (fun t ht => hb t (by omega)) (fun k hk => hr k (by omega)) 1 (by omega)]
    | succ k =>
      dsimp [east180Evol]
      rw [east180Evol_lightcone b1 b2 r1 r2 s (M + 1) (fun t ht => hb t (by omega)) (fun i hi => hr i (by omega)) k (by omega),
          east180Evol_lightcone b1 b2 r1 r2 s (M + 1) (fun t ht => hb t (by omega)) (fun i hi => hr i (by omega)) (k + 1) (by omega),
          east180Evol_lightcone b1 b2 r1 r2 s (M + 1) (fun t ht => hb t (by omega)) (fun i hi => hr i (by omega)) (k + 2) (by omega)]

private def xcol180 (m : Nat) (u : Nat → Sym180) (bit : Bool) : Nat → Nat → Bool
  | 0, s => if s < m then decide (u s ≠ .s0) else false
  | 1, s =>
    if s < m then
      if (m - 1 - s) % 2 = 0 then true
      else decide (u s = .sA)
    else if s = m then bit else false
  | k + 2, s =>
    if (s + k + 2) % 2 = m % 2 then true
    else xor true (xor (xcol180 m u bit k s) (xcol180 m u bit (k + 1) (s + 1)))

private theorem rule180_branch_and_card :
    (∀ (m : Nat) (u : Nat → Sym180), 1 ≤ m → (inBranch180 m u ↔ inProd180 m u)) ∧
    (∀ m, 1 ≤ m → cardL180 m = (m + 2) * 2 ^ (m - 1)) ∧
    (∀ t, 1 ≤ t → 4 * cardL180 (t - 1) = (t + 1) * 2 ^ t) := by
  have hzero_prop : ∀ (b r : Nat → Bool) (M t : Nat),
      (∀ j, M ≤ j → r j = false) → ∀ j, M + t ≤ j → east180Evol b r t j = false := by
    intro b r M t hr
    induction t with
    | zero => intro j hj; exact hr j (by omega)
    | succ t ih =>
      intro j hj
      cases j with
      | zero => omega
      | succ k =>
        dsimp [east180Evol]
        rw [ih k (by omega), ih (k + 1) (by omega), ih (k + 2) (by omega)]; rfl
  have hcell_step : ∀ (b r : Nat → Bool) (t k : Nat), 2 ≤ k →
      cell180 b r (t + 1) k = xor (cell180 b r t (k - 1)) (cell180 b r t k && !cell180 b r t (k + 1)) := by
    intro b r t k hk
    dsimp [cell180]
    have hne : k ≠ 1 := by omega
    have hne1 : k + 1 ≠ 1 := by omega
    simp only [hne, hne1, ↓reduceIte]
    cases hk2 : k - 2 with
    | zero =>
      have hk_eq : k = 2 := by omega
      subst hk_eq
      rfl
    | succ k' =>
      have hkm1 : k - 1 ≠ 1 := by omega
      have hsub1 : k - 1 - 2 = k' := by omega
      have hsub2 : k + 1 - 2 = k' + 2 := by omega
      simp only [hkm1, ↓reduceIte, hsub1, hsub2]
      rfl
  have hpar_trans : ∀ (m : Nat) (b r : Nat → Bool),
      (∀ j, m + 1 ≤ j → r j = false) →
      ∀ (s d : Nat), s + d ≤ m →
        leadPar (cell180 b r (s + d)) (2 * m + 6) (1 + d) = leadPar (cell180 b r s) (2 * m + 6) 1 := by
    intro m b r hr s d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hsd
      rw [show s + (d + 1) = (s + d) + 1 by omega, show 1 + (d + 1) = (1 + d) + 1 by omega]
      have hZ1 : cell180 b r (s + d) (m + 3 + (s + d)) = false := by
        dsimp [cell180]
        simp only [show m + 3 + (s + d) ≠ 1 by omega, ↓reduceIte]
        exact hzero_prop b r (m + 1) (s + d) hr _ (by omega)
      have hZ2 : cell180 b r (s + d + 1) (m + 3 + (s + d + 1)) = false := by
        dsimp [cell180]
        simp only [show m + 3 + (s + d + 1) ≠ 1 by omega, ↓reduceIte]
        exact hzero_prop b r (m + 1) (s + d + 1) hr _ (by omega)
      have hstep' : ∀ k, 1 ≤ k →
          (fun i => cell180 b r (s + d + 1) (i + 1)) k =
          xor ((fun i => cell180 b r (s + d) (i + 1)) (k - 1))
              ((fun i => cell180 b r (s + d) (i + 1)) k && !(fun i => cell180 b r (s + d) (i + 1)) (k + 1)) := by
        intro k hk
        dsimp
        have h := hcell_step b r (s + d) (k + 1) (by omega)
        rw [show k + 1 - 1 = k by omega] at h
        rw [show k - 1 + 1 = k by omega]
        exact h
      have hpar_shift : ∀ (f : Nat → Bool) (fuel j : Nat),
          leadPar (fun i => f (i + 1)) fuel j = leadPar f fuel (j + 1) := by
        intro f fuel
        have haux : ∀ n j, leadOnesAux (fun i => f (i + 1)) n j = leadOnesAux f n (j + 1) := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ihn =>
            intro j; dsimp [leadOnesAux]
            by_cases hf : f (j + 1) = true
            · simp only [hf, ↓reduceIte]; congr 1; exact ihn (j + 1)
            · simp [hf]
        intro j; dsimp [leadPar]; rw [haux fuel j]
      have hlem := lemma_180_parity
        (fun i => cell180 b r (s + d) (i + 1))
        (fun i => cell180 b r (s + d + 1) (i + 1))
        hstep' (2 * m + 6) d (m + 2 + (s + d)) (m + 2 + (s + d + 1))
        (by omega) (by simpa [show m + 2 + (s + d) + 1 = m + 3 + (s + d) by omega] using hZ1) (by omega)
        (by omega) (by simpa [show m + 2 + (s + d + 1) + 1 = m + 3 + (s + d + 1) by omega] using hZ2) (by omega)
      rw [hpar_shift, hpar_shift] at hlem
      rw [show d + 1 + 1 = 1 + d + 1 by omega, show d + 1 = 1 + d by omega] at hlem
      rw [hlem, ih (by omega)]
  have hzerowall : ∀ (m s : Nat) (b1 r1 b2 r2 : Nat → Bool),
      1 ≤ s → s < m →
      (∀ t, s < t → t < m → b1 t = b2 t) →
      (∀ j, m + 1 ≤ j → r1 j = false ∧ r2 j = false) →
      leadPar (cell180 b1 r1 s) (2 * m + 6) 1 = false →
      leadPar (cell180 b1 r1 (s - 1)) (2 * m + 6) 1 = false →
      leadPar (cell180 b2 r2 s) (2 * m + 6) 1 = false →
      leadPar (cell180 b2 r2 (s - 1)) (2 * m + 6) 1 = false →
      east180Evol b1 r1 m 0 = east180Evol b2 r2 m 0 := by
    intro m s b1 r1 b2 r2 hs1 hsm hb hrtail hp1a hp1b hp2a hp2b
    have hwall0 : ∀ (b r : Nat → Bool),
        (∀ j, m + 1 ≤ j → r j = false) →
        leadPar (cell180 b r s) (2 * m + 6) 1 = false →
        leadPar (cell180 b r (s - 1)) (2 * m + 6) 1 = false →
        ∀ t, s + 1 ≤ t → t ≤ m → cell180 b r t (t - s + 1) = false := by
      intro b r hr hpa hpb t hts htm
      have h1 := hpar_trans m b r hr s (t - s) (by omega)
      have h2 := hpar_trans m b r hr (s - 1) (t - (s - 1)) (by omega)
      rw [show s + (t - s) = t by omega, show 1 + (t - s) = t - s + 1 by omega, hpa] at h1
      rw [show s - 1 + (t - (s - 1)) = t by omega, show 1 + (t - (s - 1)) = t - s + 2 by omega, hpb] at h2
      cases hc : cell180 b r t (t - s + 1)
      · rfl
      · have hZ : cell180 b r t (m + 3 + t) = false := by
          dsimp [cell180]; simp only [show m + 3 + t ≠ 1 by omega, ↓reduceIte]
          exact hzero_prop b r (m + 1) t hr _ (by omega)
        have hrel : leadOnesAux (cell180 b r t) (2 * m + 6) (t - s + 1) =
            1 + leadOnesAux (cell180 b r t) (2 * m + 6) (t - s + 2) := by
          dsimp [leadOnesAux]
          simp only [hc, ↓reduceIte]
          congr 1
          exact leadOnesAux_zero_bound (cell180 b r t) (2 * m + 5) (2 * m + 6) (t - s + 2) (m + 3 + t)
            (by omega) (by omega) (by omega) hZ
        dsimp [leadPar] at h1 h2
        rw [hrel] at h1
        have hm2 : leadOnesAux (cell180 b r t) (2 * m + 6) (t - s + 2) % 2 = 0 := by
          cases hmod : leadOnesAux (cell180 b r t) (2 * m + 6) (t - s + 2) % 2 with
          | zero => rfl
          | succ n =>
            have : leadOnesAux (cell180 b r t) (2 * m + 6) (t - s + 2) % 2 = 1 := by omega
            simp [this] at h2
        simp [show (1 + leadOnesAux (cell180 b r t) (2 * m + 6) (t - s + 2)) % 2 = 1 by omega] at h1
    have hw1 := hwall0 b1 r1 (fun j hj => (hrtail j hj).1) hp1a hp1b
    have hw2 := hwall0 b2 r2 (fun j hj => (hrtail j hj).2) hp2a hp2b
    have htri : ∀ d, s + 1 + d ≤ m →
        ∀ j, 2 ≤ j → j ≤ (s + 1 + d) - s + 1 →
          cell180 b1 r1 (s + 1 + d) j = cell180 b2 r2 (s + 1 + d) j := by
      intro d
      induction d with
      | zero =>
        intro hd j hj1 hj2
        have hj_eq : j = 2 := by omega
        subst hj_eq
        have h1 := hw1 (s + 1) (Nat.le_refl _) (by omega)
        have h2 := hw2 (s + 1) (Nat.le_refl _) (by omega)
        rw [show s + 1 - s + 1 = 2 by omega] at h1 h2
        rw [h1, h2]
      | succ d ih =>
        intro hd j hj1 hj2
        by_cases htop : j = (s + 1 + (d + 1)) - s + 1
        · rw [htop, hw1 _ (by omega) (by omega), hw2 _ (by omega) (by omega)]
        · rw [show s + 1 + (d + 1) = (s + 1 + d) + 1 by omega]
          rw [hcell_step b1 r1 (s + 1 + d) j hj1, hcell_step b2 r2 (s + 1 + d) j hj1]
          have hL : cell180 b1 r1 (s + 1 + d) (j - 1) = cell180 b2 r2 (s + 1 + d) (j - 1) := by
            by_cases hj2' : j = 2
            · subst hj2'; dsimp [cell180]; exact hb (s + 1 + d) (by omega) (by omega)
            · exact ih (by omega) (j - 1) (by omega) (by omega)
          have hC : cell180 b1 r1 (s + 1 + d) j = cell180 b2 r2 (s + 1 + d) j :=
            ih (by omega) j hj1 (by omega)
          by_cases hright_wall : j = (s + 1 + d) - s + 1
          · rw [hL]
            rw [hright_wall, hw1 _ (by omega) (by omega), hw2 _ (by omega) (by omega)]
            simp
          · have hR : cell180 b1 r1 (s + 1 + d) (j + 1) = cell180 b2 r2 (s + 1 + d) (j + 1) :=
              ih (by omega) (j + 1) (by omega) (by omega)
            rw [hL, hC, hR]
    have hfin := htri (m - (s + 1)) (by omega) 2 (Nat.le_refl 2) (by omega)
    rw [show s + 1 + (m - (s + 1)) = m by omega] at hfin
    exact hfin
  have hbranch_iff : ∀ (m : Nat) (u : Nat → Sym180), 1 ≤ m → (inBranch180 m u ↔ inProd180 m u) := by
    intro m u hm
    constructor
    · rintro ⟨⟨b0, r0, hu0, hx0⟩, ⟨b1, r1, hu1, hx1⟩⟩
      let r0' : Nat → Bool := fun j => if j < m + 1 then r0 j else false
      let r1' : Nat → Bool := fun j => if j < m + 1 then r1 j else false
      have hu0' : ∀ s, s < m → symAt180 b0 r0' s = u s := by
        intro s hs; dsimp [symAt180]
        rw [east180Evol_lightcone b0 b0 r0' r0 s 0 (fun _ _ => rfl) (fun j hj => by dsimp [r0']; simp [show j < m + 1 by omega]) 0 (Nat.le_refl 0)]
        exact hu0 s hs
      have hu1' : ∀ s, s < m → symAt180 b1 r1' s = u s := by
        intro s hs; dsimp [symAt180]
        rw [east180Evol_lightcone b1 b1 r1' r1 s 0 (fun _ _ => rfl) (fun j hj => by dsimp [r1']; simp [show j < m + 1 by omega]) 0 (Nat.le_refl 0)]
        exact hu1 s hs
      have hx0' : east180Evol b0 r0' m 0 = false := by
        rw [east180Evol_lightcone b0 b0 r0' r0 m 0 (fun _ _ => rfl) (fun j hj => by dsimp [r0']; simp [show j < m + 1 by omega]) 0 (Nat.le_refl 0)]
        exact hx0
      have hx1' : east180Evol b1 r1' m 0 = true := by
        rw [east180Evol_lightcone b1 b1 r1' r1 m 0 (fun _ _ => rfl) (fun j hj => by dsimp [r1']; simp [show j < m + 1 by omega]) 0 (Nat.le_refl 0)]
        exact hx1
      have hb_eq : ∀ s, s < m → b0 s = b1 s := by
        intro s hs
        have h0 := hu0' s hs; have h1 := hu1' s hs
        rw [← h1] at h0; dsimp [symAt180] at h0
        cases hb0 : b0 s <;> cases hb1 : b1 s <;>
          cases he0 : east180Evol b0 r0' s 0 <;> cases he1 : east180Evol b1 r1' s 0 <;>
          rw [hb0, hb1, he0, he1] at h0 <;> first | rfl | cases h0
      have hq_step : ∀ (b r : Nat → Bool),
          (∀ j, m + 1 ≤ j → r j = false) →
          (∀ s, s < m → symAt180 b r s = u s) →
          ∀ s, s < m →
            (u s = .s0 → leadPar (cell180 b r s) (2 * m + 6) 1 = false) ∧
            (u s = .sB → leadPar (cell180 b r s) (2 * m + 6) 1 = true ∧
              (1 ≤ s → leadPar (cell180 b r (s - 1)) (2 * m + 6) 1 = false)) ∧
            (u s = .sA → 1 ≤ s →
              leadPar (cell180 b r s) (2 * m + 6) 1 = !leadPar (cell180 b r (s - 1)) (2 * m + 6) 1) := by
        intro b r hr hu s hs
        have hsym := hu s hs
        have hZ : cell180 b r s (m + 3 + s) = false := by
          dsimp [cell180]; simp only [show m + 3 + s ≠ 1 by omega, ↓reduceIte]
          exact hzero_prop b r (m + 1) s hr _ (by omega)
        have hrel_12 : cell180 b r s 1 = true →
            leadPar (cell180 b r s) (2 * m + 6) 1 = !leadPar (cell180 b r s) (2 * m + 6) 2 := by
          intro hc1
          dsimp [leadPar]
          have h1 : leadOnesAux (cell180 b r s) (2 * m + 6) 1 = 1 + leadOnesAux (cell180 b r s) (2 * m + 6) 2 := by
            dsimp [leadOnesAux]; simp only [hc1, ↓reduceIte]; congr 1
            exact leadOnesAux_zero_bound (cell180 b r s) (2 * m + 5) (2 * m + 6) 2 (m + 3 + s) (by omega) (by omega) (by omega) hZ
          rw [h1]
          have hm2 : leadOnesAux (cell180 b r s) (2 * m + 6) 2 % 2 = 0 ∨ leadOnesAux (cell180 b r s) (2 * m + 6) 2 % 2 = 1 := by omega
          rcases hm2 with hm2 | hm2 <;> simp [hm2, Nat.add_mod]
        have htrans1 : 1 ≤ s → leadPar (cell180 b r s) (2 * m + 6) 2 = leadPar (cell180 b r (s - 1)) (2 * m + 6) 1 := by
          intro hs1
          have h := hpar_trans m b r hr (s - 1) 1 (by omega)
          rw [show s - 1 + 1 = s by omega] at h; exact h
        refine ⟨?_, ?_, ?_⟩
        · intro hu0_eq
          rw [hu0_eq] at hsym
          have hbs : b s = false := by
            dsimp [symAt180] at hsym
            cases hb : b s <;> cases he : east180Evol b r s 0 <;> rw [hb, he] at hsym <;> first | rfl | cases hsym
          dsimp [leadPar]
          rw [leadOnesAux_false (cell180 b r s) (2 * m + 6) 1 (by dsimp [cell180]; exact hbs)]; rfl
        · intro huB_eq
          rw [huB_eq] at hsym
          have hbs : b s = true := by
            dsimp [symAt180] at hsym; cases hb : b s <;> rw [hb] at hsym <;> first | rfl | cases hsym
          have he0 : east180Evol b r s 0 = false := by
            dsimp [symAt180] at hsym; rw [hbs] at hsym
            cases he : east180Evol b r s 0 <;> rw [he] at hsym <;> first | rfl | cases hsym
          have hpar2 : leadPar (cell180 b r s) (2 * m + 6) 2 = false := by
            dsimp [leadPar]
            rw [leadOnesAux_false (cell180 b r s) (2 * m + 6) 2 (by dsimp [cell180]; exact he0)]; rfl
          have hpar1 : leadPar (cell180 b r s) (2 * m + 6) 1 = true := by
            rw [hrel_12 (by dsimp [cell180]; exact hbs), hpar2]; rfl
          exact ⟨hpar1, fun hs1 => by rw [← htrans1 hs1, hpar2]⟩
        · intro huA_eq hs1
          rw [huA_eq] at hsym
          have hbs : b s = true := by
            dsimp [symAt180] at hsym; cases hb : b s <;> rw [hb] at hsym <;> first | rfl | cases hsym
          rw [hrel_12 (by dsimp [cell180]; exact hbs), htrans1 hs1]
      have hm1_ok : u (m - 1) = .s0 ∨ u (m - 1) = .sA := by
        cases hum : u (m - 1) with
        | s0 => exact Or.inl rfl
        | sA => exact Or.inr rfl
        | sB =>
          have he0 : east180Evol b0 r0' (m - 1) 0 = false := by
            have h := hu0' (m - 1) (by omega); rw [hum] at h; dsimp [symAt180] at h
            cases hb : b0 (m - 1) <;> cases he : east180Evol b0 r0' (m - 1) 0 <;> rw [hb, he] at h <;> first | rfl | cases h
          have he1 : east180Evol b1 r1' (m - 1) 0 = false := by
            have h := hu1' (m - 1) (by omega); rw [hum] at h; dsimp [symAt180] at h
            cases hb : b1 (m - 1) <;> cases he : east180Evol b1 r1' (m - 1) 0 <;> rw [hb, he] at h <;> first | rfl | cases h
          have hm_eq : m = (m - 1) + 1 := by omega
          rw [hm_eq] at hx0' hx1'
          dsimp [east180Evol] at hx0' hx1'
          rw [he0, hb_eq (m - 1) (by omega)] at hx0'
          rw [he1] at hx1'
          simp [rule180, Rule30QuadraticLeftPermutive.bxor] at hx0' hx1'
          rw [hx0'] at hx1'; cases hx1'
      have hex_par_m2 : 2 ≤ m →
          leadPar (cell180 b0 r0' (m - 2)) (2 * m + 6) 1 = true ∨
          leadPar (cell180 b1 r1' (m - 2)) (2 * m + 6) 1 = true := by
        intro hm2
        have hm_eq : m = (m - 1) + 1 := by omega
        have hstep0 : east180Evol b0 r0' m 0 = xor (b0 (m - 1)) (east180Evol b0 r0' (m - 1) 0 && !east180Evol b0 r0' (m - 1) 1) := by
          have h := congrArg (fun n => east180Evol b0 r0' n 0) hm_eq
          exact h
        have hstep1 : east180Evol b1 r1' m 0 = xor (b1 (m - 1)) (east180Evol b1 r1' (m - 1) 0 && !east180Evol b1 r1' (m - 1) 1) := by
          have h := congrArg (fun n => east180Evol b1 r1' n 0) hm_eq
          exact h
        rw [hx0'] at hstep0; rw [hx1', ← hb_eq (m - 1) (by omega)] at hstep1
        have hor : (east180Evol b0 r0' (m - 1) 0 = true ∧ east180Evol b0 r0' (m - 1) 1 = false) ∨
                   (east180Evol b1 r1' (m - 1) 0 = true ∧ east180Evol b1 r1' (m - 1) 1 = false) := by
          have htab : ∀ b a0 a1 c0 c1 : Bool,
              false = xor b (a0 && !a1) → true = xor b (c0 && !c1) →
              (a0 = true ∧ a1 = false) ∨ (c0 = true ∧ c1 = false) := by decide
          exact htab _ _ _ _ _ hstep0 hstep1
        rcases hor with ⟨ha0, ha1⟩ | ⟨hc0, hc1⟩
        · left
          have htr := hpar_trans m b0 r0' (fun j hj => by dsimp [r0']; simp [show ¬(j < m + 1) by omega]) (m - 2) 1 (by omega)
          rw [show m - 2 + 1 = m - 1 by omega] at htr
          rw [← htr]; dsimp [leadPar, leadOnesAux, cell180]; simp [ha0, ha1]
        · right
          have htr := hpar_trans m b1 r1' (fun j hj => by dsimp [r1']; simp [show ¬(j < m + 1) by omega]) (m - 2) 1 (by omega)
          rw [show m - 2 + 1 = m - 1 by omega] at htr
          rw [← htr]; dsimp [leadPar, leadOnesAux, cell180]; simp [hc0, hc1]
      have hno_viol : ∀ (d : Nat), d < m →
          (∀ t, m - 1 - d < t → t < m →
            if (m - 1 - t) % 2 = 0 then (u t = .s0 ∨ u t = .sA) else (u t = .sA ∨ u t = .sB)) →
          if (m - 1 - (m - 1 - d)) % 2 = 0 then (u (m - 1 - d) = .s0 ∨ u (m - 1 - d) = .sA)
          else (u (m - 1 - d) = .sA ∨ u (m - 1 - d) = .sB) := by
        intro d hd hgt
        cases d with
        | zero => simpa using hm1_ok
        | succ d =>
          let s := m - 1 - (d + 1)
          have hm2 : 2 ≤ m := by omega
          have hstep0 := hq_step b0 r0' (fun j hj => by dsimp [r0']; simp [show ¬(j < m + 1) by omega]) hu0'
          have hstep1 := hq_step b1 r1' (fun j hj => by dsimp [r1']; simp [show ¬(j < m + 1) by omega]) hu1'
          have hcontra_of_q :
              leadPar (cell180 b0 r0' s) (2 * m + 6) 1 = decide ((m - 1 - s) % 2 = 0) →
              leadPar (cell180 b1 r1' s) (2 * m + 6) 1 = decide ((m - 1 - s) % 2 = 0) →
              False := by
            intro hqs0 hqs1
            have hlock : ∀ (k : Nat), k ≤ d →
                leadPar (cell180 b0 r0' (s + k)) (2 * m + 6) 1 = decide ((m - 1 - (s + k)) % 2 = 0) ∧
                leadPar (cell180 b1 r1' (s + k)) (2 * m + 6) 1 = decide ((m - 1 - (s + k)) % 2 = 0) := by
              intro k
              induction k with
              | zero => intro _; exact ⟨hqs0, hqs1⟩
              | succ k ihk =>
                intro hkd
                obtain ⟨hp0, hp1⟩ := ihk (by omega)
                have ht_lt : s + (k + 1) < m := by omega
                have hprod_t := hgt (s + (k + 1)) (by omega) ht_lt
                have hsub_eq : s + (k + 1) - 1 = s + k := by omega
                by_cases hpar : (m - 1 - (s + (k + 1))) % 2 = 0
                · simp only [hpar, ↓reduceIte] at hprod_t ⊢
                  have hpar_prev : decide ((m - 1 - (s + k)) % 2 = 0) = false := by
                    simp [show (m - 1 - (s + k)) % 2 ≠ 0 by omega]
                  rw [hpar_prev] at hp0 hp1
                  rcases hprod_t with hu0_t | huA_t
                  · have hqt0 := (hstep0 (s + (k + 1)) ht_lt).1 hu0_t
                    have hqt1 := (hstep1 (s + (k + 1)) ht_lt).1 hu0_t
                    have heq_m := hzerowall m (s + (k + 1)) b0 r0' b1 r1' (by omega) (by omega)
                      (fun z _ hz => hb_eq z hz)
                      (fun j hj => by dsimp [r0', r1']; simp [show ¬(j < m + 1) by omega])
                      hqt0 (by rw [hsub_eq]; exact hp0) hqt1 (by rw [hsub_eq]; exact hp1)
                    rw [hx0', hx1'] at heq_m; cases heq_m
                  · have hqt0 := (hstep0 (s + (k + 1)) ht_lt).2.2 huA_t (by omega)
                    have hqt1 := (hstep1 (s + (k + 1)) ht_lt).2.2 huA_t (by omega)
                    rw [hsub_eq, hp0] at hqt0; rw [hsub_eq, hp1] at hqt1
                    exact ⟨hqt0, hqt1⟩
                · simp only [hpar, ↓reduceIte] at hprod_t ⊢
                  have hpar_prev : decide ((m - 1 - (s + k)) % 2 = 0) = true := by
                    simp [show (m - 1 - (s + k)) % 2 = 0 by omega]
                  rw [hpar_prev] at hp0 hp1
                  rcases hprod_t with huA_t | huB_t
                  · have hqt0 := (hstep0 (s + (k + 1)) ht_lt).2.2 huA_t (by omega)
                    have hqt1 := (hstep1 (s + (k + 1)) ht_lt).2.2 huA_t (by omega)
                    rw [hsub_eq, hp0] at hqt0; rw [hsub_eq, hp1] at hqt1
                    exact ⟨hqt0, hqt1⟩
                  · have hbad := (hstep0 (s + (k + 1)) ht_lt).2.1 huB_t |>.2 (by omega)
                    rw [hsub_eq, hp0] at hbad; cases hbad
            obtain ⟨hm2_0, hm2_1⟩ := hlock d (Nat.le_refl d)
            have hsd_eq : s + d = m - 2 := by omega
            rw [hsd_eq] at hm2_0 hm2_1
            have hodd1 : decide ((m - 1 - (m - 2)) % 2 = 0) = false := by
              simp [show (m - 1 - (m - 2)) % 2 ≠ 0 by omega]
            rw [hodd1] at hm2_0 hm2_1
            rcases hex_par_m2 hm2 with h0 | h1
            · rw [h0] at hm2_0; cases hm2_0
            · rw [h1] at hm2_1; cases hm2_1
          change if (m - 1 - s) % 2 = 0 then (u s = .s0 ∨ u s = .sA) else (u s = .sA ∨ u s = .sB)
          by_cases hpar : (m - 1 - s) % 2 = 0
          · simp only [hpar, ↓reduceIte]
            cases hus : u s with
            | s0 => exact Or.inl rfl
            | sA => exact Or.inr rfl
            | sB =>
              exact False.elim (hcontra_of_q
                (by rw [show decide ((m - 1 - s) % 2 = 0) = true by simp [hpar]]; exact (hstep0 s (by omega)).2.1 hus |>.1)
                (by rw [show decide ((m - 1 - s) % 2 = 0) = true by simp [hpar]]; exact (hstep1 s (by omega)).2.1 hus |>.1))
          · simp only [hpar, ↓reduceIte]
            cases hus : u s with
            | sA => exact Or.inl rfl
            | sB => exact Or.inr rfl
            | s0 =>
              exact False.elim (hcontra_of_q
                (by rw [show decide ((m - 1 - s) % 2 = 0) = false by simp [hpar]]; exact (hstep0 s (by omega)).1 hus)
                (by rw [show decide ((m - 1 - s) % 2 = 0) = false by simp [hpar]]; exact (hstep1 s (by omega)).1 hus))
      have hall_d : ∀ (d : Nat), d < m →
          ∀ t, m - 1 - d ≤ t → t < m →
            if (m - 1 - t) % 2 = 0 then (u t = .s0 ∨ u t = .sA) else (u t = .sA ∨ u t = .sB) := by
        intro d
        induction d with
        | zero =>
          intro _ t ht1 ht2
          have ht_eq : t = m - 1 := by omega
          subst ht_eq; simpa using hm1_ok
        | succ d ih =>
          intro hd t ht1 ht2
          by_cases hgt : m - 1 - d ≤ t
          · exact ih (by omega) t hgt ht2
          · have ht_eq : t = m - 1 - (d + 1) := by omega
            subst ht_eq
            exact hno_viol (d + 1) hd (fun z hz1 hz2 => ih (by omega) z (by omega) hz2)
      intro s hs
      exact hall_d (m - 1) (by omega) s (by omega) hs
    · intro hprod
      let b : Nat → Bool := fun s => if s < m then decide (u s ≠ .s0) else false
      have hodd_one : ∀ (bit : Bool) (k s : Nat),
          (k = 0 → s < m) → s + k ≤ m → (s + k) % 2 = m % 2 → xcol180 m u bit k s = true := by
        intro bit k s hk0 hsk hpar
        cases k with
        | zero =>
          dsimp [xcol180]
          have hlt : s < m := hk0 rfl
          have hp := hprod s hlt
          simp only [show (m - 1 - s) % 2 ≠ 0 by omega, ↓reduceIte] at hp
          simp only [hlt, ↓reduceIte]
          rcases hp with h | h <;> simp [h]
        | succ k1 =>
          cases k1 with
          | zero =>
            dsimp [xcol180]
            have hlt : s < m := by omega
            have hev : (m - 1 - s) % 2 = 0 := by omega
            simp [hlt, hev]
          | succ k2 =>
            dsimp [xcol180]
            have hev : (s + k2 + 2) % 2 = m % 2 := by omega
            simp [hev]
      have hX_rec : ∀ (bit : Bool) (k s : Nat),
          s + (k + 1) ≤ m →
          xcol180 m u bit (k + 1) (s + 1) =
            rule180 (xcol180 m u bit k s) (xcol180 m u bit (k + 1) s) (xcol180 m u bit (k + 2) s) := by
        intro bit k s hsk
        by_cases hpar : (s + (k + 1)) % 2 = m % 2
        · have hc1 : xcol180 m u bit (k + 1) s = true := hodd_one bit (k + 1) s (fun h => by cases h) hsk hpar
          have hpar2 : (s + k + 2) % 2 ≠ m % 2 := by omega
          have hc2 : xcol180 m u bit (k + 2) s = xor true (xor (xcol180 m u bit k s) (xcol180 m u bit (k + 1) (s + 1))) := by
            dsimp [xcol180]; simp only [hpar2, ↓reduceIte]
          rw [hc1, hc2]
          dsimp [rule180, Rule30QuadraticLeftPermutive.bxor]
          cases xcol180 m u bit k s <;> cases xcol180 m u bit (k + 1) (s + 1) <;> rfl
        · have hcL : xcol180 m u bit k s = true := hodd_one bit k s (fun _ => by omega) (by omega) (by omega)
          have hcN : xcol180 m u bit (k + 1) (s + 1) = true := hodd_one bit (k + 1) (s + 1) (fun h => by cases h) (by omega) (by omega)
          have hcR : xcol180 m u bit (k + 2) s = true := by
            dsimp [xcol180]
            have hev : (s + k + 2) % 2 = m % 2 := by omega
            simp [hev]
          rw [hcL, hcN, hcR]; simp [rule180, Rule30QuadraticLeftPermutive.bxor]
      have hX_evol : ∀ (bit : Bool) (s k : Nat),
          s + k ≤ m → east180Evol b (fun j => xcol180 m u bit (j + 1) 0) s k = xcol180 m u bit (k + 1) s := by
        intro bit s
        induction s with
        | zero => intro _ _; rfl
        | succ s ih =>
          intro k hsk
          cases k with
          | zero =>
            dsimp [east180Evol]
            rw [ih 0 (by omega), ih 1 (by omega)]
            exact (hX_rec bit 0 s (by omega)).symm
          | succ k =>
            dsimp [east180Evol]
            rw [ih k (by omega), ih (k + 1) (by omega), ih (k + 2) (by omega)]
            exact (hX_rec bit (k + 1) s (by omega)).symm
      have hreal : ∀ bit : Bool,
          ∃ b' r' : Nat → Bool, (∀ s, s < m → symAt180 b' r' s = u s) ∧ east180Evol b' r' m 0 = bit := by
        intro bit
        refine ⟨b, fun j => xcol180 m u bit (j + 1) 0, ?_, ?_⟩
        · intro s hs
          dsimp [symAt180]
          rw [hX_evol bit s 0 (by omega)]
          dsimp [b, xcol180]
          simp only [hs, ↓reduceIte]
          have hp := hprod s hs
          by_cases hpar : (m - 1 - s) % 2 = 0
          · simp only [hpar, ↓reduceIte] at hp ⊢
            rcases hp with h0 | hA
            · rw [h0]; rfl
            · rw [hA]; rfl
          · simp only [hpar, ↓reduceIte] at hp ⊢
            rcases hp with hA | hB
            · rw [hA]; rfl
            · rw [hB]; rfl
        · rw [hX_evol bit m 0 (Nat.le_refl m)]
          dsimp [xcol180]; simp
      exact ⟨hreal false, hreal true⟩
  have hcardL : ∀ m, 1 ≤ m → cardL180 m = (m + 2) * 2 ^ (m - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => decide
      | succ m =>
        rw [cardL180.eq_2, ih (by omega)]
        have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ']
        rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, h1]
        calc 2 * ((m + 1 + 2) * 2 ^ m) + 2 * 2 ^ m
            = (2 * (m + 1 + 2) + 2) * 2 ^ m := by rw [← Nat.mul_assoc, ← Nat.add_mul]
          _ = (m + 1 + 1 + 2) * (2 * 2 ^ m) := by
              rw [← Nat.mul_assoc]; congr 1; omega
  refine ⟨hbranch_iff, hcardL, ?_⟩
  intro t ht
  cases t with
  | zero => omega
  | succ t =>
    cases t with
    | zero => decide
    | succ t =>
      rw [show t + 1 + 1 - 1 = t + 1 by omega, hcardL (t + 1) (by omega)]
      have h1 : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [Nat.pow_succ', Nat.pow_succ', ← Nat.mul_assoc]
      rw [show t + 1 - 1 = t by omega, h1]
      calc 4 * ((t + 1 + 2) * 2 ^ t) = (t + 1 + 2) * (4 * 2 ^ t) := by ac_rfl
        _ = (t + 1 + 1 + 1) * (4 * 2 ^ t) := by congr 1

/-- Separation between Rule 30 (`Rule30Jen.rule`) and Rule 180 (`Rule30QuadraticLeftPermutive.rule180`)
on strip-splitting collapse and exact strip counts. For Rule 30, `Ystrip (lpStep g30) 3` is
empty (every element of depth 1 avoids isolated ones and every element of depth 2 vanishes on all
`j ≥ 1`). For Rule 180, the `(2 * t - 1)`-bit light-speed preimage count of `0 ^ t` satisfies
`6 * cnt0_180 t = 4 ^ t + 2` and `3 * cnt0_180 t = 2 ^ (2 * t - 1) + 1` for all `t ≥ 1`, and the
eastern branching set equals `inProd180 m` for all `m ≥ 1`. Separately, the numerical recurrence
`cardL180` satisfies `cardL180 m = (m + 2) * 2 ^ (m - 1)` for `m ≥ 1` and
`4 * cardL180 (t - 1) = (t + 1) * 2 ^ t` for `t ≥ 1`. -/
theorem rule30_vs_rule180_strip_collapse_and_exact_counts :
    (∀ (x : Nat → Bool) (j : Nat),
      lpStep g30 x j = rule (x j) (x (j + 1)) (x (j + 2)) ∧
      lpStep rule180Right x j = rule180 (x j) (x (j + 1)) (x (j + 2))) ∧
    (∀ y : Nat → Bool, Ystrip (lpStep g30) 2 y → ∀ j, 1 ≤ j → y j = false) ∧
    (∀ y : Nat → Bool, ¬ Ystrip (lpStep g30) 3 y) ∧
    (∀ t : Nat, 1 ≤ t → 6 * cnt0_180 t = 4 ^ t + 2 ∧ 3 * cnt0_180 t = 2 ^ (2 * t - 1) + 1) ∧
    (∀ (m : Nat) (u : Nat → Sym180), 1 ≤ m → (inBranch180 m u ↔ inProd180 m u)) ∧
    (∀ m : Nat, 1 ≤ m → cardL180 m = (m + 2) * 2 ^ (m - 1)) ∧
    (∀ t : Nat, 1 ≤ t → 4 * cardL180 (t - 1) = (t + 1) * 2 ^ t) := by
  refine ⟨?_, fun _ hy => y2_strip_eq_zero_tail hy, y3_strip_empty, rule180_zero_atom_exact,
          rule180_branch_and_card.1, rule180_branch_and_card.2.1, rule180_branch_and_card.2.2⟩
  intro x j
  exact ⟨rfl, rfl⟩


/-! ## Section 5: Escaping Eastern Soliton on `Rule30Realization.rh` and `Rule30Realization.evol` -/

/-- Base eastern half-line configuration `010^∞` on `p ≥ 1`: black solely at site `2`. -/
def solitonE (p : Int) : Bool := decide (p = 2)

/-- Two-step invariant for the speed-`+1` escaping eastern soliton on `p ≥ 1`: `E` and `F` agree on
all `p ≥ 1` except `2 * k + 3`, hold `(false, true, false)` on `E` at `(2 * k + 1, 2 * k + 2,
2 * k + 3)` with `F (2 * k + 3) = true`, and `E` vanishes beyond `2 * k + 3`. -/
def SolitonInv (k : Nat) (E F : Int → Bool) : Prop :=
  (∀ p : Int, 1 ≤ p → p ≠ (2 * k + 3 : Int) → E p = F p) ∧
  E (2 * k + 1 : Int) = false ∧ E (2 * k + 2 : Int) = true ∧ E (2 * k + 3 : Int) = false ∧
  F (2 * k + 3 : Int) = true ∧
  (∀ p : Int, (2 * k + 3 : Int) < p → E p = false)

private theorem soliton_two_step {k : Nat} {c : Nat → Bool} {E F : Int → Bool}
    (h : SolitonInv k E F) (t : Nat)
    (hE : E = rh solitonE c t) (hF : F = rh (flipSite 3 solitonE) c t) :
    SolitonInv (k + 1) (rh solitonE c (t + 2)) (rh (flipSite 3 solitonE) c (t + 2)) := by
  obtain ⟨hEq, hE0, hE1, hE2, hF2, hTail⟩ := h
  have hF0 : F (2 * k + 1 : Int) = false := (hEq (2 * k + 1 : Int) (by omega) (by omega)).symm.trans hE0
  have hF1 : F (2 * k + 2 : Int) = true := (hEq (2 * k + 2 : Int) (by omega) (by omega)).symm.trans hE1
  have hFTail : ∀ p : Int, (2 * k + 3 : Int) < p → F p = false := fun p hp =>
    (hEq p (by omega) (by omega)).symm.trans (hTail p hp)
  let E1 := rh solitonE c (t + 1)
  let F1 := rh (flipSite 3 solitonE) c (t + 1)
  have hE1_def : ∀ p : Int, E1 p = rule (if p = 1 then c t else E (p - 1)) (E p) (E (p + 1)) := by
    intro p; simp [E1, rh, hE]
  have hF1_def : ∀ p : Int, F1 p = rule (if p = 1 then c t else F (p - 1)) (F p) (F (p + 1)) := by
    intro p; simp [F1, rh, hF]
  have hE2_def : ∀ p : Int,
      rh solitonE c (t + 2) p = rule (if p = 1 then c (t + 1) else E1 (p - 1)) (E1 p) (E1 (p + 1)) := by
    intro p; rfl
  have hF2_def : ∀ p : Int,
      rh (flipSite 3 solitonE) c (t + 2) p =
        rule (if p = 1 then c (t + 1) else F1 (p - 1)) (F1 p) (F1 (p + 1)) := by
    intro p; rfl
  have h1Eq : ∀ p : Int, 1 ≤ p → p ≠ (2 * k + 3 : Int) → p ≠ (2 * k + 4 : Int) → E1 p = F1 p := by
    intro p hp hp3 hp4
    rw [hE1_def p, hF1_def p]
    by_cases hp1 : p = 1
    · subst hp1
      simp only [↓reduceIte, show (1 : Int) + 1 = 2 by omega,
                 hEq 1 (by omega) (by omega), hEq 2 (by omega) (by omega)]
    · simp only [hp1, ↓reduceIte]
      by_cases hp2 : p = (2 * k + 2 : Int)
      · subst hp2
        have hpm1 : (2 * k + 2 : Int) - 1 = (2 * k + 1 : Int) := by omega
        have hpp1 : (2 * k + 2 : Int) + 1 = (2 * k + 3 : Int) := by omega
        rw [hpm1, hpp1, hE0, hE1, hE2, hF0, hF1, hF2]; rfl
      · rw [hEq (p - 1) (by omega) (by omega), hEq p (by omega) (by omega),
            hEq (p + 1) (by omega) (by omega)]
  have hE1_2 : E1 (2 * k + 2 : Int) = true := by
    rw [hE1_def]
    simp only [show (2 * k + 2 : Int) ≠ 1 by omega, ↓reduceIte,
               show (2 * k + 2 : Int) - 1 = (2 * k + 1 : Int) by omega,
               show (2 * k + 2 : Int) + 1 = (2 * k + 3 : Int) by omega,
               hE0, hE1, hE2]; rfl
  have hF1_2 : F1 (2 * k + 2 : Int) = true := by
    rw [hF1_def]
    simp only [show (2 * k + 2 : Int) ≠ 1 by omega, ↓reduceIte,
               show (2 * k + 2 : Int) - 1 = (2 * k + 1 : Int) by omega,
               show (2 * k + 2 : Int) + 1 = (2 * k + 3 : Int) by omega,
               hF0, hF1, hF2]; rfl
  have hE1_3 : E1 (2 * k + 3 : Int) = true := by
    rw [hE1_def]
    simp only [show (2 * k + 3 : Int) ≠ 1 by omega, ↓reduceIte,
               show (2 * k + 3 : Int) - 1 = (2 * k + 2 : Int) by omega,
               hE1, hE2, hTail ((2 * k + 3 : Int) + 1) (by omega)]; rfl
  have hF1_3 : F1 (2 * k + 3 : Int) = false := by
    rw [hF1_def]
    simp only [show (2 * k + 3 : Int) ≠ 1 by omega, ↓reduceIte,
               show (2 * k + 3 : Int) - 1 = (2 * k + 2 : Int) by omega,
               hF1, hF2, hFTail ((2 * k + 3 : Int) + 1) (by omega)]; rfl
  have hE1_4 : E1 (2 * k + 4 : Int) = false := by
    rw [hE1_def]
    simp only [show (2 * k + 4 : Int) ≠ 1 by omega, ↓reduceIte,
               show (2 * k + 4 : Int) - 1 = (2 * k + 3 : Int) by omega,
               hE2, hTail (2 * k + 4 : Int) (by omega), hTail ((2 * k + 4 : Int) + 1) (by omega)]; rfl
  have hF1_4 : F1 (2 * k + 4 : Int) = true := by
    rw [hF1_def]
    simp only [show (2 * k + 4 : Int) ≠ 1 by omega, ↓reduceIte,
               show (2 * k + 4 : Int) - 1 = (2 * k + 3 : Int) by omega,
               hF2, hFTail (2 * k + 4 : Int) (by omega), hFTail ((2 * k + 4 : Int) + 1) (by omega)]; rfl
  have hE1_tail : ∀ p : Int, (2 * k + 4 : Int) < p → E1 p = false := by
    intro p hp
    rw [hE1_def]
    simp only [show p ≠ 1 by omega, ↓reduceIte,
               hTail (p - 1) (by omega), hTail p (by omega), hTail (p + 1) (by omega)]; rfl
  have hF1_tail : ∀ p : Int, (2 * k + 4 : Int) < p → F1 p = false := by
    intro p hp
    rw [hF1_def]
    simp only [show p ≠ 1 by omega, ↓reduceIte,
               hFTail (p - 1) (by omega), hFTail p (by omega), hFTail (p + 1) (by omega)]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hne
    rw [hE2_def p, hF2_def p]
    by_cases hp1 : p = 1
    · subst hp1
      simp only [↓reduceIte, show (1 : Int) + 1 = 2 by omega,
                 h1Eq 1 (by omega) (by omega) (by omega),
                 h1Eq 2 (by omega) (by omega) (by omega)]
    · simp only [hp1, ↓reduceIte]
      by_cases hm2 : p = (2 * k + 2 : Int)
      · subst hm2
        have hpm1 : (2 * k + 2 : Int) - 1 = (2 * k + 1 : Int) := by omega
        have hpp1 : (2 * k + 2 : Int) + 1 = (2 * k + 3 : Int) := by omega
        rw [hpm1, hpp1, h1Eq (2 * k + 1 : Int) (by omega) (by omega) (by omega),
            hE1_2, hF1_2, hE1_3, hF1_3]
        simp [rule]
      · by_cases hm3 : p = (2 * k + 3 : Int)
        · subst hm3
          have hpm1 : (2 * k + 3 : Int) - 1 = (2 * k + 2 : Int) := by omega
          have hpp1 : (2 * k + 3 : Int) + 1 = (2 * k + 4 : Int) := by omega
          rw [hpm1, hpp1, hE1_2, hF1_2, hE1_3, hF1_3, hE1_4, hF1_4]; rfl
        · by_cases hm4 : p = (2 * k + 4 : Int)
          · subst hm4
            have hpm1 : (2 * k + 4 : Int) - 1 = (2 * k + 3 : Int) := by omega
            have hpp1 : (2 * k + 4 : Int) + 1 = (2 * k + 5 : Int) := by omega
            rw [hpm1, hpp1, hE1_3, hF1_3, hE1_4, hF1_4,
                hE1_tail (2 * k + 5 : Int) (by omega), hF1_tail (2 * k + 5 : Int) (by omega)]; rfl
          · rw [h1Eq (p - 1) (by omega) (by omega) (by omega),
                h1Eq p (by omega) (by omega) (by omega),
                h1Eq (p + 1) (by omega) (by omega) (by omega)]
  · rw [hE2_def]
    have hq : (2 * ((k + 1 : Nat) : Int) + 1) = (2 * (k : Int) + 3) := by omega
    rw [hq]
    simp only [show (2 * (k : Int) + 3) ≠ 1 by omega, ↓reduceIte,
               show (2 * (k : Int) + 3) - 1 = (2 * (k : Int) + 2) by omega,
               show (2 * (k : Int) + 3) + 1 = (2 * (k : Int) + 4) by omega,
               hE1_2, hE1_3, hE1_4]; rfl
  · rw [hE2_def]
    have hq : (2 * ((k + 1 : Nat) : Int) + 2) = (2 * (k : Int) + 4) := by omega
    rw [hq]
    simp only [show (2 * (k : Int) + 4) ≠ 1 by omega, ↓reduceIte,
               show (2 * (k : Int) + 4) - 1 = (2 * (k : Int) + 3) by omega,
               hE1_3, hE1_4, hE1_tail ((2 * (k : Int) + 4) + 1) (by omega)]; rfl
  · rw [hE2_def]
    have hq : (2 * ((k + 1 : Nat) : Int) + 3) = (2 * (k : Int) + 5) := by omega
    rw [hq]
    simp only [show (2 * (k : Int) + 5) ≠ 1 by omega, ↓reduceIte,
               show (2 * (k : Int) + 5) - 1 = (2 * (k : Int) + 4) by omega,
               hE1_4, hE1_tail (2 * (k : Int) + 5) (by omega),
               hE1_tail ((2 * (k : Int) + 5) + 1) (by omega)]; rfl
  · rw [hF2_def]
    have hq : (2 * ((k + 1 : Nat) : Int) + 3) = (2 * (k : Int) + 5) := by omega
    rw [hq]
    simp only [show (2 * (k : Int) + 5) ≠ 1 by omega, ↓reduceIte,
               show (2 * (k : Int) + 5) - 1 = (2 * (k : Int) + 4) by omega,
               hF1_4, hF1_tail (2 * (k : Int) + 5) (by omega),
               hF1_tail ((2 * (k : Int) + 5) + 1) (by omega)]; rfl
  · intro p hp
    rw [hE2_def]
    simp only [show p ≠ 1 by omega, ↓reduceIte,
               hE1_tail (p - 1) (by omega), hE1_tail p (by omega), hE1_tail (p + 1) (by omega)]; rfl

/-- Escaping eastern soliton on `Rule30Realization.rh`, `Rule30Realization.conf`, and
`Rule30Realization.evol`. For every driving column `c : Nat → Bool`: (1) at every even time `2 * k`,
`rh solitonE c (2 * k)` and `rh (flipSite 3 solitonE) c (2 * k)` satisfy `SolitonInv k`, so their
sole difference moves strictly eastward at `p = 2 * k + 3`; (2) column `1` agrees at every time
`t : Nat`; (3) the two bi-infinite configurations `conf (flipSite 3 solitonE) c` and
`flipSite 3 (conf solitonE c)` are equal (differing solely at site `3`); and (4) their full Rule 30
evolutions agree at every time `t : Nat` on the entire half-space `p ≤ 1`. -/
theorem escaping_soliton_on_driven_east_never_reaches_column_one (c : Nat → Bool) :
    (∀ k : Nat, SolitonInv k (rh solitonE c (2 * k)) (rh (flipSite 3 solitonE) c (2 * k))) ∧
    (∀ t : Nat, rh solitonE c t 1 = rh (flipSite 3 solitonE) c t 1) ∧
    conf (flipSite 3 solitonE) c = flipSite 3 (conf solitonE c) ∧
    (∀ (t : Nat) (p : Int), p ≤ 1 →
      evol (conf solitonE c) t p = evol (conf (flipSite 3 solitonE) c) t p) := by
  have hinv : ∀ k : Nat, SolitonInv k (rh solitonE c (2 * k)) (rh (flipSite 3 solitonE) c (2 * k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p _ hne
        simp [rh, solitonE, flipSite, show p ≠ 3 by omega]
      · rfl
      · rfl
      · rfl
      · rfl
      · intro p hp
        simp [rh, solitonE]; omega
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      exact soliton_two_step ih (2 * k) rfl rfl
  have hcol1 : ∀ t : Nat, rh solitonE c t 1 = rh (flipSite 3 solitonE) c t 1 := by
    intro t
    by_cases hpar : t % 2 = 0
    · have ht : t = 2 * (t / 2) := by omega
      rw [ht]
      exact (hinv (t / 2)).1 1 (by omega) (by omega)
    · have ht : t = 2 * (t / 2) + 1 := by omega
      rw [ht]
      change rule (c (2 * (t / 2))) (rh solitonE c (2 * (t / 2)) 1) (rh solitonE c (2 * (t / 2)) 2) =
             rule (c (2 * (t / 2))) (rh (flipSite 3 solitonE) c (2 * (t / 2)) 1)
                  (rh (flipSite 3 solitonE) c (2 * (t / 2)) 2)
      rw [(hinv (t / 2)).1 1 (by omega) (by omega), (hinv (t / 2)).1 2 (by omega) (by omega)]
  have hlc : ∀ m t : Nat, lc solitonE c m t = lc (flipSite 3 solitonE) c m t := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro t
      match m with
      | 0 => rfl
      | 1 =>
        simp only [lc, ycol, hcol1 t]
      | m + 2 =>
        simp only [lc, ih (m + 1) (by omega) (t + 1), ih (m + 1) (by omega) t, ih m (by omega) t]
  have hconf : conf (flipSite 3 solitonE) c = flipSite 3 (conf solitonE c) := by
    funext p
    by_cases hp1 : 1 ≤ p
    · by_cases hp3 : p = 3
      · subst hp3; simp [conf, flipSite]
      · simp [conf, flipSite, hp1, hp3]
    · have hp3 : p ≠ 3 := by omega
      simp [conf, flipSite, hp1, hp3, hlc]
  refine ⟨hinv, hcol1, hconf, ?_⟩
  intro t p hp
  rw [evol_conf, evol_conf]
  by_cases hp1 : 1 ≤ p
  · have hp_eq : p = 1 := by omega
    subst hp_eq
    simp only [hp1, ↓reduceIte, hcol1 t]
  · simp only [hp1, ↓reduceIte, hlc]

end Ruliology.CellularAutomata.Rule30FiberDualityAndSolitonSeparation
