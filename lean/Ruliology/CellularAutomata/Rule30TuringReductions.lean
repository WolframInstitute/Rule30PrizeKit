module

public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30Problem3Bounds
public import Ruliology.CellularAutomata.Rule30WhiteSeed

/-!
# One-tape Turing combinators, Problem 3 reductions to `blackCount` parity, and dyadic shell bounds

This module builds three table-free one-tape Turing machine combinators on `Rule30Problem3.Machine`
and links `Problem3`, `Problem3Verbal`, and `Problem3Robust` to `blackCount` parity, `xorDerivCenter`,
`cellW`, `cell135`, and unconditional dyadic-shell lower bounds:

- `computes_succ_and_pred_machines`: zero-extra-symbol `+1` and `-1` input preprocessors.
- `computes_pairOpMachine`: contiguous-visited-span two-query Boolean combinator in `6*T1 + T2 + 6` steps.
- `hard_shift_and_eventually_eq_iff`: two-way invariance of `HardLinear`, `HardSublinear`, and `HardRobust`
  under shifts, complement, and finite-prefix modifications.
- `problem3_hierarchy_implies_blackCountParity_and_seed_equivalences`: transfers all three Problem 3
  hardness levels to Problem 2's cumulative parity `blackCountParity`, plus `cellW`/`cell135`/`cell · (-1)`.
- `unconditional_jen_dyadic_shell_time_and_space_bounds`: unconditional dyadic-shell time and space bounds
  for `(center, cellW · 0)` and `(center, cell135 · 0)`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TuringReductions
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30WhiteSeed
open Ruliology.CellularAutomata.Rule30Problem3
open Ruliology.CellularAutomata.Rule30Problem3Bounds
/-! ### 1. Binary bit-length, trailing-ones carry/borrow specification, and `runFrom` composition -/

/-- Binary bit-length of `n : Nat` (`0` at `0`, `floor(log2 n) + 1` for `n >= 1`). -/
def bitLen (n : Nat) : Nat :=
  if n = 0 then 0 else 1 + bitLen (n / 2)
termination_by n
decreasing_by omega

/-- Number of trailing `1`-bits of `n` (equivalently, trailing `0`-bits of `n + 1`). -/
def trailingOnes (n : Nat) : Nat :=
  if n % 2 = 1 then 1 + trailingOnes (n / 2) else 0
termination_by n
decreasing_by omega

private theorem tape_noop {α : Type} (tp : Int -> α) (h : Int) :
    (fun i : Int => if i = h then tp h else tp i) = tp := by
  funext i; by_cases hi : i = h
  · subst hi; simp
  · simp [hi]

private theorem cfg_inr_eq {M : Machine} {c1 c2 : Cfg M}
    (hs : c1.state.val = c2.state.val) (hh : c1.head = c2.head) (ht : c1.tape = c2.tape) :
    (Sum.inr c1 : Bool ⊕ Cfg M) = Sum.inr c2 := by
  cases c1; cases c2; dsimp only at hs hh ht
  have hsf := Fin.ext hs
  subst hsf; subst hh; subst ht; rfl

private theorem tr_move_bounds (d : Move) (h : Int) : h - 1 ≤ d.apply h ∧ d.apply h ≤ h + 1 := by
  cases d <;> simp [Move.apply] <;> omega

private theorem trailingOnes_le_bitLen (n : Nat) : trailingOnes n ≤ bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold trailingOnes bitLen
    by_cases h1 : n % 2 = 1
    · have hn0 : n ≠ 0 := by omega
      rw [ite_eq_left h1, ite_eq_right hn0]
      have := ih (n / 2) (by omega); omega
    · rw [ite_eq_right h1]; exact Nat.zero_le _

private theorem bitLen_le_self (n : Nat) : bitLen n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold bitLen
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0]; omega
    · rw [ite_eq_right hn0]
      have := ih (n / 2) (by omega); omega

private theorem bitLen_bounds_pos : forall {n : Nat}, 1 ≤ n ->
    1 ≤ bitLen n ∧ 2 ^ (bitLen n - 1) ≤ n ∧ n < 2 ^ bitLen n := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      have hb1 : bitLen 1 = 1 := by rw [bitLen.eq_1]; simp [bitLen.eq_1]
      rw [hb1]; simp
    · obtain ⟨hb1, hlo, hhi⟩ := ih (n / 2) (by omega) (by omega)
      have hbn : bitLen n = 1 + bitLen (n / 2) := by rw [bitLen.eq_1, ite_eq_right (by omega)]
      refine ⟨by omega, ?_, ?_⟩
      · have he : bitLen n - 1 = (bitLen (n / 2) - 1) + 1 := by omega
        rw [he, Nat.pow_succ]; omega
      · have he : bitLen n = bitLen (n / 2) + 1 := by omega
        rw [he, Nat.pow_succ]; omega

private theorem trailingOnes_spec (n : Nat) :
    (forall j : Nat, j < trailingOnes n -> n.testBit j = true ∧ 2 ^ j ≤ n ∧ (n + 1).testBit j = false ∧ 2 ^ j ≤ n + 1) ∧
    n.testBit (trailingOnes n) = false ∧
    (n + 1).testBit (trailingOnes n) = true ∧ 2 ^ (trailingOnes n) ≤ n + 1 ∧
    (2 ^ (trailingOnes n + 1) ≤ n + 1 ↔ 2 ^ (trailingOnes n) ≤ n) ∧
    (forall j : Nat, trailingOnes n < j -> (n + 1).testBit j = n.testBit j ∧ (2 ^ j ≤ n + 1 ↔ 2 ^ j ≤ n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · have hc : trailingOnes n = 1 + trailingOnes (n / 2) := by rw [trailingOnes.eq_1, ite_eq_left hodd]
      have hn_eq : 2 * (n / 2) + 1 = n := by omega
      have hdiv1 : (n + 1) / 2 = n / 2 + 1 := by omega
      obtain ⟨hlow, hcz, hc1, hcpow, hcmsb, hhigh⟩ := ih (n / 2) (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; cases j with
        | zero =>
          refine ⟨?_, by omega, ?_, by omega⟩
          · rw [Nat.testBit_zero]; simp; omega
          · rw [Nat.testBit_zero]; simp; omega
        | succ k =>
          obtain ⟨t1, p1, t2, p2⟩ := hlow k (by omega)
          rw [Nat.testBit_succ, Nat.testBit_succ, hdiv1, Nat.pow_succ]
          exact ⟨t1, by omega, t2, by omega⟩
      · have he : trailingOnes n = (trailingOnes (n / 2)).succ := by omega
        rw [he, Nat.testBit_succ]; exact hcz
      · have he : trailingOnes n = (trailingOnes (n / 2)).succ := by omega
        rw [he, Nat.testBit_succ, hdiv1]; exact hc1
      · have he : trailingOnes n = trailingOnes (n / 2) + 1 := by omega
        have hmul2 := Nat.mul_le_mul_right 2 hcpow
        rw [he, Nat.pow_succ]; omega
      · have he1 : trailingOnes n + 1 = (trailingOnes (n / 2) + 1) + 1 := by omega
        have he0 : trailingOnes n = trailingOnes (n / 2) + 1 := by omega
        rw [Nat.pow_succ] at hcmsb
        rw [he1, he0, Nat.pow_succ, Nat.pow_succ]
        constructor
        · intro hp; have := hcmsb.mp (by omega); omega
        · intro hp; have := hcmsb.mpr (by omega); omega
      · intro j hj; cases j with
        | zero => omega
        | succ k =>
          obtain ⟨teq, peq⟩ := hhigh k (by omega)
          rw [Nat.testBit_succ, Nat.testBit_succ, hdiv1, Nat.pow_succ]
          refine ⟨teq, ?_⟩
          constructor
          · intro hp; have := peq.mp (by omega); omega
          · intro hp; have := peq.mpr (by omega); omega
    · have hc : trailingOnes n = 0 := by rw [trailingOnes.eq_1, ite_eq_right hodd]
      have hn_even : 2 * (n / 2) = n := by omega
      have hdiv1 : (n + 1) / 2 = n / 2 := by omega
      rw [hc]
      refine ⟨fun _ hj => by omega, ?_, ?_, by simp, ?_, ?_⟩
      · rw [Nat.testBit_zero]; simp; omega
      · rw [Nat.testBit_zero]; simp; omega
      · simp only [Nat.zero_add, Nat.pow_zero, Nat.pow_one]; omega
      · intro j hj; cases j with
        | zero => omega
        | succ k =>
          rw [Nat.testBit_succ, Nat.testBit_succ, hdiv1, Nat.pow_succ]
          exact ⟨rfl, by omega⟩

private theorem init_tape_succ_rel (M : Machine) (n : Nat) :
    let c := trailingOnes n
    (forall j : Nat, j < c -> (M.init n).tape (j : Int) = ⟨2, by omega⟩ ∧ (M.init (n + 1)).tape (j : Int) = ⟨1, by omega⟩) ∧
    (M.init n).tape (c : Int) ≠ ⟨2, by omega⟩ ∧
    (M.init (n + 1)).tape (c : Int) = ⟨2, by omega⟩ ∧
    ((M.init (n + 1)).tape ((c + 1 : Nat) : Int) = ⟨0, by omega⟩ -> (M.init n).tape (c : Int) = ⟨0, by omega⟩) ∧
    ((M.init (n + 1)).tape ((c + 1 : Nat) : Int) ≠ ⟨0, by omega⟩ -> (M.init n).tape (c : Int) = ⟨1, by omega⟩) ∧
    (forall i : Int, (i < 0 ∨ (c : Int) < i) -> (M.init (n + 1)).tape i = (M.init n).tape i) := by
  obtain ⟨hlow, hcz, hc1, hcpow, hcmsb, hhigh⟩ := trailingOnes_spec n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨tn, pn, tn1, pn1⟩ := hlow j hj
    have hj0 : (0 : Int) ≤ (j : Int) := by omega
    have hto : (j : Int).toNat = j := rfl
    simp [Machine.init, hj0, hto, pn, pn1, tn, tn1]
  · have hc0 : (0 : Int) ≤ (trailingOnes n : Int) := by omega
    have hto : (trailingOnes n : Int).toNat = trailingOnes n := rfl
    simp only [Machine.init, hc0, hto, hcz, Bool.false_eq_true, ↓reduceIte, true_and]
    split <;> intro heq <;> cases heq
  · have hc0 : (0 : Int) ≤ (trailingOnes n : Int) := by omega
    have hto : (trailingOnes n : Int).toNat = trailingOnes n := rfl
    simp [Machine.init, hc0, hto, hcpow, hc1]
  · intro hblank
    have hc1_0 : (0 : Int) ≤ ((trailingOnes n + 1 : Nat) : Int) := by omega
    have hto1 : ((trailingOnes n + 1 : Nat) : Int).toNat = trailingOnes n + 1 := rfl
    simp only [Machine.init, hc1_0, hto1, true_and] at hblank
    have hnot_p1 : ¬ (2 ^ (trailingOnes n + 1) ≤ n + 1) := by
      intro hp1; rw [ite_eq_left hp1] at hblank; split at hblank <;> cases hblank
    have hnot_p0 : ¬ (2 ^ trailingOnes n ≤ n) := fun hp0 => hnot_p1 (hcmsb.mpr hp0)
    have hc0 : (0 : Int) ≤ (trailingOnes n : Int) := by omega
    have hto0 : (trailingOnes n : Int).toNat = trailingOnes n := rfl
    simp [Machine.init, hc0, hto0, hnot_p0]
  · intro hnonblank
    have hc1_0 : (0 : Int) ≤ ((trailingOnes n + 1 : Nat) : Int) := by omega
    have hto1 : ((trailingOnes n + 1 : Nat) : Int).toNat = trailingOnes n + 1 := rfl
    simp only [Machine.init, hc1_0, hto1, true_and] at hnonblank
    have hp1 : 2 ^ (trailingOnes n + 1) ≤ n + 1 :=
      Classical.byContradiction fun hnp => by rw [ite_eq_right hnp] at hnonblank; exact hnonblank rfl
    have hp0 : 2 ^ trailingOnes n ≤ n := hcmsb.mp hp1
    have hc0 : (0 : Int) ≤ (trailingOnes n : Int) := by omega
    have hto0 : (trailingOnes n : Int).toNat = trailingOnes n := rfl
    simp [Machine.init, hc0, hto0, hp0, hcz]
  · intro i hi
    rcases hi with hneg | hgt
    · have hn0 : ¬ ((0 : Int) ≤ i) := by omega
      simp [Machine.init, hn0]
    · have hi0 : (0 : Int) ≤ i := by omega
      have hk : trailingOnes n < i.toNat := by omega
      obtain ⟨teq, peq⟩ := hhigh i.toNat hk
      simp only [Machine.init, hi0, true_and, teq]
      by_cases hp : 2 ^ i.toNat ≤ n
      · rw [ite_eq_left (peq.mpr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun h => hp (peq.mp h)), ite_eq_right hp]

/-- Multi-step execution starting from an arbitrary configuration `c : Cfg M`. -/
def runFrom {M : Machine} (c : Cfg M) : Nat -> Bool ⊕ Cfg M
  | 0 => .inr c
  | t + 1 => match runFrom c t with
    | .inl b => .inl b
    | .inr c' => c'.step

private theorem run_eq_runFrom (M : Machine) (n : Nat) : forall t : Nat, M.run n t = runFrom (M.init n) t
  | 0 => rfl
  | t + 1 => by rw [Machine.run, runFrom, run_eq_runFrom M n t]; rfl

private theorem runFrom_add {M : Machine} (c : Cfg M) (t1 : Nat) : forall t2 : Nat,
    runFrom c (t1 + t2) = match runFrom c t1 with | .inl b => .inl b | .inr c1 => runFrom c1 t2
  | 0 => by cases runFrom c t1 <;> rfl
  | t2 + 1 => by
      rw [← Nat.add_assoc, runFrom, runFrom_add c t1 t2]
      cases runFrom c t1 <;> rfl

private theorem runFrom_chain {M : Machine} {c c1 : Cfg M} {t1 t2 : Nat}
    (h1 : runFrom c t1 = Sum.inr c1) : runFrom c (t1 + t2) = runFrom c1 t2 := by
  rw [runFrom_add, h1]

private theorem runFrom_one {M : Machine} (c : Cfg M) : runFrom c 1 = c.step := rfl

private theorem runFrom_two {M : Machine} (c : Cfg M) :
    runFrom c 2 = match c.step with | .inl b => .inl b | .inr c1 => c1.step := rfl

private theorem runFrom_embed {M M' : Machine}
    (emb : Fin (M.q + 1) -> Fin (M'.q + 1))
    (fSym : Fin (M.s + 3) -> Fin (M'.s + 3))
    (hδ : forall (p : Fin (M.q + 1)) (a : Fin (M.s + 3)),
      M'.δ (emb p) (fSym a) = match M.δ p a with
        | .inl b => .inl b
        | .inr (p', a', d) => .inr (emb p', fSym a', d)) :
    forall (t : Nat) (c : Cfg M),
      runFrom (M := M') ⟨emb c.state, c.head, fun i => fSym (c.tape i)⟩ t =
      match runFrom c t with
      | .inl b => .inl b
      | .inr c' => .inr ⟨emb c'.state, c'.head, fun i => fSym (c'.tape i)⟩ := by
  intro t c; induction t with
  | zero => rfl
  | succ t ih =>
    rw [runFrom, runFrom, ih]
    cases hrt : runFrom c t with
    | inl b => rfl
    | inr c1 =>
      dsimp only [Cfg.step]
      rw [hδ c1.state (c1.tape c1.head)]
      cases M.δ c1.state (c1.tape c1.head) with
      | inl b => rfl
      | inr pad =>
        rcases pad with ⟨p', a', d⟩; dsimp only
        congr 1; congr 1; funext i; split <;> rfl

/-! ### 2. `succMachine` and `predMachine`: zero-extra-symbol binary `+1` and `-1` preprocessors -/

/-- In-place `+1` input preprocessor (`s := M.s`, `q := M.q + 2`): increments the binary input `n`
to `n + 1` in `2 * trailingOnes n + 2` steps and then runs `M`. -/
abbrev succMachine (M : Machine) : Machine where
  q := M.q + 2
  s := M.s
  δ := fun p a =>
    if p.val = 0 then
      if a.val = 2 then .inr (⟨0, by omega⟩, ⟨1, by omega⟩, .right)
      else .inr (⟨1, by omega⟩, ⟨2, by omega⟩, .left)
    else if p.val = 1 then
      if a.val = 0 then .inr (⟨2, by omega⟩, a, .right)
      else .inr (⟨1, by omega⟩, a, .left)
    else
      match M.δ ⟨p.val - 2, by omega⟩ a with
      | .inl b => .inl b
      | .inr (p', a', d) => .inr (⟨p'.val + 2, by omega⟩, a', d)

private def smSt (M : Machine) (k : Nat) (hk : k < M.q + 2 + 1) : Fin ((succMachine M).q + 1) := ⟨k, hk⟩

private theorem sm_step_0 (M : Machine) (h : Int) (tp : Int -> Fin (M.s + 3)) :
    Cfg.step (M := succMachine M) ⟨smSt M 0 (by omega), h, tp⟩ =
      if (tp h).val = 2 then
        Sum.inr ⟨smSt M 0 (by omega), h + 1, fun i => if i = h then ⟨1, by omega⟩ else tp i⟩
      else
        Sum.inr ⟨smSt M 1 (by omega), h - 1, fun i => if i = h then ⟨2, by omega⟩ else tp i⟩ := by
  unfold Cfg.step succMachine smSt; simp only [↓reduceIte]
  by_cases hv : (tp h).val = 2
  · simp only [hv, ↓reduceIte, Move.apply]
  · simp only [hv, ↓reduceIte, Move.apply]

private theorem sm_step_1 (M : Machine) (h : Int) (tp : Int -> Fin (M.s + 3)) :
    Cfg.step (M := succMachine M) ⟨smSt M 1 (by omega), h, tp⟩ =
      if (tp h).val = 0 then Sum.inr ⟨smSt M 2 (by omega), h + 1, tp⟩
      else Sum.inr ⟨smSt M 1 (by omega), h - 1, tp⟩ := by
  unfold Cfg.step succMachine smSt; simp only [show ¬(1 = 0) by decide, ↓reduceIte]
  by_cases hv : (tp h).val = 0
  · simp only [hv, ↓reduceIte, Move.apply, tape_noop]
  · simp only [hv, ↓reduceIte, Move.apply, tape_noop]

/-- In-place `-1` input preprocessor (`s := M.s`, `q := M.q + 5`): halts in `1` step with `b0` on `0`,
otherwise decrements `n + 1` to `n` in `2 * trailingOnes n + 5` steps and runs `M`. -/
abbrev predMachine (M : Machine) (b0 : Bool) : Machine where
  q := M.q + 5
  s := M.s
  δ := fun p a =>
    if p.val = 0 then
      if a.val = 0 then .inl b0
      else if a.val = 1 then .inr (⟨0, by omega⟩, ⟨2, by omega⟩, .right)
      else .inr (⟨1, by omega⟩, a, .right)
    else if p.val = 1 then
      if a.val = 0 then .inr (⟨2, by omega⟩, a, .left)
      else .inr (⟨3, by omega⟩, a, .left)
    else if p.val = 2 then
      .inr (⟨4, by omega⟩, ⟨0, by omega⟩, .left)
    else if p.val = 3 then
      .inr (⟨4, by omega⟩, ⟨1, by omega⟩, .left)
    else if p.val = 4 then
      if a.val = 0 then .inr (⟨5, by omega⟩, a, .right)
      else .inr (⟨4, by omega⟩, a, .left)
    else
      match M.δ ⟨p.val - 5, by omega⟩ a with
      | .inl b => .inl b
      | .inr (p', a', d) => .inr (⟨p'.val + 5, by omega⟩, a', d)

private def pmSt (M : Machine) (b0 : Bool) (k : Nat) (hk : k < M.q + 5 + 1) : Fin ((predMachine M b0).q + 1) := ⟨k, hk⟩

private theorem pm_step_0 (M : Machine) (b0 : Bool) (h : Int) (tp : Int -> Fin (M.s + 3)) :
    Cfg.step (M := predMachine M b0) ⟨pmSt M b0 0 (by omega), h, tp⟩ =
      if (tp h).val = 0 then Sum.inl b0
      else if (tp h).val = 1 then
        Sum.inr ⟨pmSt M b0 0 (by omega), h + 1, fun i => if i = h then ⟨2, by omega⟩ else tp i⟩
      else Sum.inr ⟨pmSt M b0 1 (by omega), h + 1, tp⟩ := by
  unfold Cfg.step predMachine pmSt; simp only [↓reduceIte]
  by_cases hv0 : (tp h).val = 0
  · simp only [hv0, ↓reduceIte]
  · simp only [hv0, ↓reduceIte]
    by_cases hv1 : (tp h).val = 1
    · simp only [hv1, ↓reduceIte, Move.apply]
    · simp only [hv1, ↓reduceIte, Move.apply, tape_noop]

private theorem pm_step_1 (M : Machine) (b0 : Bool) (h : Int) (tp : Int -> Fin (M.s + 3)) :
    Cfg.step (M := predMachine M b0) ⟨pmSt M b0 1 (by omega), h, tp⟩ =
      if (tp h).val = 0 then Sum.inr ⟨pmSt M b0 2 (by omega), h - 1, tp⟩
      else Sum.inr ⟨pmSt M b0 3 (by omega), h - 1, tp⟩ := by
  unfold Cfg.step predMachine pmSt; simp only [show ¬(1 = 0) by decide, ↓reduceIte]
  by_cases hv : (tp h).val = 0
  · simp only [hv, ↓reduceIte, Move.apply, tape_noop]
  · simp only [hv, ↓reduceIte, Move.apply, tape_noop]

private theorem pm_step_2 (M : Machine) (b0 : Bool) (h : Int) (tp : Int -> Fin (M.s + 3)) :
    Cfg.step (M := predMachine M b0) ⟨pmSt M b0 2 (by omega), h, tp⟩ =
      Sum.inr ⟨pmSt M b0 4 (by omega), h - 1, fun i => if i = h then ⟨0, by omega⟩ else tp i⟩ := by
  unfold Cfg.step predMachine pmSt; rfl

private theorem pm_step_3 (M : Machine) (b0 : Bool) (h : Int) (tp : Int -> Fin (M.s + 3)) :
    Cfg.step (M := predMachine M b0) ⟨pmSt M b0 3 (by omega), h, tp⟩ =
      Sum.inr ⟨pmSt M b0 4 (by omega), h - 1, fun i => if i = h then ⟨1, by omega⟩ else tp i⟩ := by
  unfold Cfg.step predMachine pmSt; rfl

private theorem pm_step_4 (M : Machine) (b0 : Bool) (h : Int) (tp : Int -> Fin (M.s + 3)) :
    Cfg.step (M := predMachine M b0) ⟨pmSt M b0 4 (by omega), h, tp⟩ =
      if (tp h).val = 0 then Sum.inr ⟨pmSt M b0 5 (by omega), h + 1, tp⟩
      else Sum.inr ⟨pmSt M b0 4 (by omega), h - 1, tp⟩ := by
  unfold Cfg.step predMachine pmSt
  simp only [show ¬(4 = 0) by decide, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, show ¬(4 = 3) by decide, ↓reduceIte]
  by_cases hv : (tp h).val = 0
  · simp only [hv, ↓reduceIte, Move.apply, tape_noop]
  · simp only [hv, ↓reduceIte, Move.apply, tape_noop]

/-- **Successor & Predecessor Machine Theorem (`computes_succ_and_pred_machines`):**
1. `Computes M f T` implies `Computes (succMachine M) (fun n => f (n + 1)) (fun n => T (n + 1) + 2 * bitLen n + 2)`;
2. `Computes M f T` implies `Computes (predMachine M b0) (fun n => match n with | 0 => b0 | m + 1 => f m) (fun n => T (n - 1) + 2 * bitLen n + 5)`. -/
theorem computes_succ_and_pred_machines {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat}
    (hM : Computes M f T) (b0 : Bool) :
    Computes (succMachine M) (fun n => f (n + 1)) (fun n => T (n + 1) + 2 * bitLen n + 2) ∧
    Computes (predMachine M b0) (fun n => match n with | 0 => b0 | m + 1 => f m)
      (fun n => T (n - 1) + 2 * bitLen n + 5) := by
  constructor
  · have hphase : forall n : Nat,
        runFrom ((succMachine M).init n) (2 * trailingOnes n + 2) =
        Sum.inr ⟨smSt M 2 (by omega), 0, (M.init (n + 1)).tape⟩ := by
      intro n
      let c := trailingOnes n
      obtain ⟨hlow, hnc2, hc1_2, _, _, hrest⟩ := init_tape_succ_rel M n
      let carryTape (k : Nat) : Int -> Fin (M.s + 3) := fun i =>
        if 0 ≤ i ∧ i < (k : Int) then (M.init (n + 1)).tape i else (M.init n).tape i
      have hcarry : forall k : Nat, k ≤ c ->
          runFrom ((succMachine M).init n) k = Sum.inr ⟨smSt M 0 (by omega), (k : Int), carryTape k⟩ := by
        intro k hk; induction k with
        | zero =>
          rw [runFrom]; refine cfg_inr_eq rfl rfl ?_
          funext i; dsimp only [carryTape]; rw [ite_eq_right (by omega)]; rfl
        | succ k ih =>
          rw [runFrom, ih (by omega)]; dsimp only; rw [sm_step_0]
          obtain ⟨htk2, htk1⟩ := hlow k (by omega)
          have hcur : (carryTape k (k : Int)).val = 2 := by
            dsimp only [carryTape]; rw [ite_eq_right (by omega), htk2]
          rw [ite_eq_left hcur]
          refine cfg_inr_eq rfl (by dsimp only; omega) ?_
          funext i; dsimp only [carryTape]
          by_cases hik : i = (k : Int)
          · subst hik; rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩]; exact htk1.symm
          · simp only [hik, ↓reduceIte]
            by_cases hi_lt : 0 ≤ i ∧ i < (k : Int)
            · rw [ite_eq_left hi_lt, ite_eq_left ⟨hi_lt.1, by omega⟩]
            · rw [ite_eq_right hi_lt, ite_eq_right (by omega)]
      have hturn : runFrom ((succMachine M).init n) (c + 1) =
          Sum.inr ⟨smSt M 1 (by omega), (c : Int) - 1, (M.init (n + 1)).tape⟩ := by
        rw [runFrom, hcarry c (Nat.le_refl c)]; dsimp only; rw [sm_step_0]
        have hcur : (carryTape c (c : Int)).val ≠ 2 := by
          dsimp only [carryTape]; rw [ite_eq_right (by omega)]
          intro hv; exact hnc2 (Fin.ext hv)
        rw [ite_eq_right hcur]
        refine cfg_inr_eq rfl rfl ?_
        funext i; dsimp only [carryTape]
        by_cases hic : i = (c : Int)
        · subst hic; rw [ite_eq_left rfl]; dsimp only [c]; exact hc1_2.symm
        · simp only [hic, ↓reduceIte]
          by_cases hlt : 0 ≤ i ∧ i < (c : Int)
          · rw [ite_eq_left hlt]
          · rw [ite_eq_right hlt]; exact (hrest i (by omega)).symm
      have hret : forall m : Nat, m ≤ c ->
          runFrom (M := succMachine M) ⟨smSt M 1 (by omega), (m : Int) - 1, (M.init (n + 1)).tape⟩ (m + 1) =
          Sum.inr ⟨smSt M 2 (by omega), 0, (M.init (n + 1)).tape⟩ := by
        intro m hm; induction m with
        | zero =>
          rw [Nat.zero_add, runFrom_one, sm_step_1]
          have hm1 : ((M.init (n + 1)).tape (((0 : Nat) : Int) - 1)).val = 0 := by simp [Machine.init]
          rw [ite_eq_left hm1]; exact cfg_inr_eq rfl (by dsimp only; omega) rfl
        | succ k ih =>
          obtain ⟨_, hk1⟩ := hlow k (by omega)
          have hs1 : runFrom (M := succMachine M) ⟨smSt M 1 (by omega), ((k + 1 : Nat) : Int) - 1, (M.init (n + 1)).tape⟩ 1 =
              Sum.inr ⟨smSt M 1 (by omega), (k : Int) - 1, (M.init (n + 1)).tape⟩ := by
            rw [runFrom_one, sm_step_1]
            have heh : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
            have hnz : ((M.init (n + 1)).tape (((k + 1 : Nat) : Int) - 1)).val ≠ 0 := by rw [heh, hk1]; dsimp only; omega
            rw [ite_eq_right hnz]; exact cfg_inr_eq rfl (by dsimp only; omega) rfl
          rw [show k + 1 + 1 = 1 + (k + 1) by omega, runFrom_chain hs1]
          exact ih (by omega)
      have htot : 2 * c + 2 = (c + 1) + (c + 1) := by omega
      rw [htot, runFrom_chain hturn]; exact hret c (Nat.le_refl c)
    have hemb : forall (n t : Nat),
        runFrom (M := succMachine M) ⟨smSt M 2 (by omega), 0, (M.init (n + 1)).tape⟩ t =
        match M.run (n + 1) t with
        | .inl b => .inl b
        | .inr c' => .inr ⟨smSt M (c'.state.val + 2) (by have := c'.state.isLt; omega), c'.head, c'.tape⟩ := by
      intro n t; rw [run_eq_runFrom M (n + 1) t]
      exact runFrom_embed (M := M) (M' := succMachine M)
        (fun p => smSt M (p.val + 2) (by have := p.isLt; omega)) id
        (fun p a => by
          dsimp only [succMachine, smSt, id]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have hp : (⟨p.val + 2 - 2, by omega⟩ : Fin (M.q + 1)) = p := Fin.ext (by dsimp only; omega)
          cases h : M.δ p a with
          | inl b => have hL : M.δ ⟨p.val + 2 - 2, by omega⟩ a = .inl b := by rw [hp, h]
                     rw [hL]
          | inr pad => rcases pad with ⟨p', a', d⟩
                       have hL : M.δ ⟨p.val + 2 - 2, by omega⟩ a = .inr (p', a', d) := by rw [hp, h]
                       rw [hL]) t (M.init (n + 1))
    have hcomp_raw : Computes (succMachine M) (fun n => f (n + 1))
        (fun n => 2 * trailingOnes n + 2 + T (n + 1)) := fun n => by
      rw [run_eq_runFrom, runFrom_chain (hphase n), hemb n (T (n + 1)), hM (n + 1)]
    refine hcomp_raw.mono fun n => ?_
    have := trailingOnes_le_bitLen n; omega
  · have hcomp_raw : Computes (predMachine M b0) (fun n => match n with | 0 => b0 | m + 1 => f m)
        (fun n => match n with | 0 => 1 | m + 1 => 2 * trailingOnes m + 5 + T m) := by
      intro k; cases k with
      | zero =>
        dsimp only; rw [run_eq_runFrom, runFrom_one]
        have hstep_z0 := pm_step_0 M b0 0 ((M.init 0).tape)
        have ht0 : ((M.init 0).tape 0).val = 0 := by simp [Machine.init]
        rw [ite_eq_left ht0] at hstep_z0; exact hstep_z0
      | succ n =>
        let z := trailingOnes n
        obtain ⟨hlow, hnz2, hz1_2, hblank_imp, hnonblank_imp, hrest⟩ := init_tape_succ_rel M n
        let bTape (k : Nat) : Int -> Fin (M.s + 3) := fun i =>
          if 0 ≤ i ∧ i < (k : Int) then (M.init n).tape i else (M.init (n + 1)).tape i
        have hborrow : forall k : Nat, k ≤ z ->
            runFrom ((predMachine M b0).init (n + 1)) k = Sum.inr ⟨pmSt M b0 0 (by omega), (k : Int), bTape k⟩ := by
          intro k hk; induction k with
          | zero =>
            rw [runFrom]; refine cfg_inr_eq rfl rfl ?_
            funext i; dsimp only [bTape]; rw [ite_eq_right (by omega)]; rfl
          | succ k ih =>
            rw [runFrom, ih (by omega)]; dsimp only; rw [pm_step_0]
            obtain ⟨htk2, htk1⟩ := hlow k (by omega)
            have hcur : (bTape k (k : Int)).val = 1 := by
              dsimp only [bTape]; rw [ite_eq_right (by omega), htk1]
            rw [ite_eq_right (by omega), ite_eq_left hcur]
            refine cfg_inr_eq rfl (by dsimp only; omega) ?_
            funext i; dsimp only [bTape]
            by_cases hik : i = (k : Int)
            · subst hik; rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩]; exact htk2.symm
            · simp only [hik, ↓reduceIte]
              by_cases hi_lt : 0 ≤ i ∧ i < (k : Int)
              · rw [ite_eq_left hi_lt, ite_eq_left ⟨hi_lt.1, by omega⟩]
              · rw [ite_eq_right hi_lt, ite_eq_right (by omega)]
        have hstep_z : runFrom ((predMachine M b0).init (n + 1)) (z + 1) =
            Sum.inr ⟨pmSt M b0 1 (by omega), ((z + 1 : Nat) : Int), bTape z⟩ := by
          rw [runFrom, hborrow z (Nat.le_refl z)]; dsimp only; rw [pm_step_0]
          have hcur : (bTape z (z : Int)).val = 2 := by
            dsimp only [bTape]; rw [ite_eq_right (by omega), hz1_2]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact cfg_inr_eq rfl (by dsimp only; omega) rfl
        have hpeek_fix : runFrom ((predMachine M b0).init (n + 1)) (z + 3) =
            Sum.inr ⟨pmSt M b0 4 (by omega), (z : Int) - 1, (M.init n).tape⟩ := by
          have hsplit2 : z + 3 = (z + 1) + 2 := by omega
          rw [hsplit2, runFrom_chain hstep_z]
          have hzp1 : bTape z ((z + 1 : Nat) : Int) = (M.init (n + 1)).tape ((z + 1 : Nat) : Int) := by
            dsimp only [bTape]; rw [ite_eq_right (by omega)]
          by_cases hbl : (M.init (n + 1)).tape ((z + 1 : Nat) : Int) = ⟨0, by omega⟩
          · have hnz0 := hblank_imp hbl
            have hbl_v : (bTape z ((z + 1 : Nat) : Int)).val = 0 := by rw [hzp1, hbl]
            have hs1 : Cfg.step (M := predMachine M b0) ⟨pmSt M b0 1 (by omega), ((z + 1 : Nat) : Int), bTape z⟩ =
                Sum.inr ⟨pmSt M b0 2 (by omega), (z : Int), bTape z⟩ := by
              rw [pm_step_1, ite_eq_left hbl_v]; exact cfg_inr_eq rfl (by dsimp only; omega) rfl
            rw [runFrom_two, hs1]; dsimp only; rw [pm_step_2]
            refine cfg_inr_eq rfl rfl ?_; funext i; dsimp only [bTape]
            by_cases hiz : i = (z : Int)
            · subst hiz; rw [ite_eq_left rfl]; dsimp only [z]; exact hnz0.symm
            · simp only [hiz, ↓reduceIte]
              by_cases hlt : 0 ≤ i ∧ i < (z : Int)
              · rw [ite_eq_left hlt]
              · rw [ite_eq_right hlt]; exact hrest i (by omega)
          · have hnz1 := hnonblank_imp hbl
            have hbl_v : (bTape z ((z + 1 : Nat) : Int)).val ≠ 0 := by
              rw [hzp1]; intro hv; exact hbl (Fin.ext hv)
            have hs1 : Cfg.step (M := predMachine M b0) ⟨pmSt M b0 1 (by omega), ((z + 1 : Nat) : Int), bTape z⟩ =
                Sum.inr ⟨pmSt M b0 3 (by omega), (z : Int), bTape z⟩ := by
              rw [pm_step_1, ite_eq_right hbl_v]; exact cfg_inr_eq rfl (by dsimp only; omega) rfl
            rw [runFrom_two, hs1]; dsimp only; rw [pm_step_3]
            refine cfg_inr_eq rfl rfl ?_; funext i; dsimp only [bTape]
            by_cases hiz : i = (z : Int)
            · subst hiz; rw [ite_eq_left rfl]; dsimp only [z]; exact hnz1.symm
            · simp only [hiz, ↓reduceIte]
              by_cases hlt : 0 ≤ i ∧ i < (z : Int)
              · rw [ite_eq_left hlt]
              · rw [ite_eq_right hlt]; exact hrest i (by omega)
        have hret : forall m : Nat, m ≤ z ->
            runFrom (M := predMachine M b0) ⟨pmSt M b0 4 (by omega), (m : Int) - 1, (M.init n).tape⟩ (m + 1) =
            Sum.inr ⟨pmSt M b0 5 (by omega), 0, (M.init n).tape⟩ := by
          intro m hm; induction m with
          | zero =>
            rw [Nat.zero_add, runFrom_one, pm_step_4]
            have hm1 : ((M.init n).tape (((0 : Nat) : Int) - 1)).val = 0 := by simp [Machine.init]
            rw [ite_eq_left hm1]; exact cfg_inr_eq rfl (by dsimp only; omega) rfl
          | succ k ih =>
            obtain ⟨hk2, _⟩ := hlow k (by omega)
            have hs1 : runFrom (M := predMachine M b0) ⟨pmSt M b0 4 (by omega), ((k + 1 : Nat) : Int) - 1, (M.init n).tape⟩ 1 =
                Sum.inr ⟨pmSt M b0 4 (by omega), (k : Int) - 1, (M.init n).tape⟩ := by
              rw [runFrom_one, pm_step_4]
              have heh : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
              have hnz : ((M.init n).tape (((k + 1 : Nat) : Int) - 1)).val ≠ 0 := by rw [heh, hk2]; dsimp only; omega
              rw [ite_eq_right hnz]; exact cfg_inr_eq rfl (by dsimp only; omega) rfl
            rw [show k + 1 + 1 = 1 + (k + 1) by omega, runFrom_chain hs1]
            exact ih (by omega)
        have hemb : forall t : Nat,
            runFrom (M := predMachine M b0) ⟨pmSt M b0 5 (by omega), 0, (M.init n).tape⟩ t =
            match M.run n t with
            | .inl b => .inl b
            | .inr c' => .inr ⟨pmSt M b0 (c'.state.val + 5) (by have := c'.state.isLt; omega), c'.head, c'.tape⟩ := by
          intro t; rw [run_eq_runFrom M n t]
          exact runFrom_embed (M := M) (M' := predMachine M b0)
            (fun p => pmSt M b0 (p.val + 5) (by have := p.isLt; omega)) id
            (fun p a => by
              dsimp only [predMachine, pmSt, id]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)]
              have hp : (⟨p.val + 5 - 5, by omega⟩ : Fin (M.q + 1)) = p := Fin.ext (by dsimp only; omega)
              cases h : M.δ p a with
              | inl b => have hL : M.δ ⟨p.val + 5 - 5, by omega⟩ a = .inl b := by rw [hp, h]
                         rw [hL]
              | inr pad => rcases pad with ⟨p', a', d⟩
                           have hL : M.δ ⟨p.val + 5 - 5, by omega⟩ a = .inr (p', a', d) := by rw [hp, h]
                           rw [hL]) t (M.init n)
        have htot2 : 2 * z + 4 + T n = (z + 3) + ((z + 1) + T n) := by omega
        have hrun4 : (predMachine M b0).run (n + 1) (2 * z + 4 + T n) = .inl (f n) := by
          rw [run_eq_runFrom, htot2, runFrom_chain hpeek_fix, runFrom_chain (hret z (Nat.le_refl z)), hemb (T n), hM n]
        dsimp only
        have he_step : 2 * trailingOnes n + 5 + T n = (2 * z + 4 + T n) + 1 := by omega
        rw [he_step]; exact Machine.run_add hrun4 1
    refine hcomp_raw.mono fun k => ?_
    cases k with
    | zero => dsimp only; omega
    | succ n =>
      dsimp only
      have h1 := trailingOnes_le_bitLen n
      have h2 : bitLen n ≤ bitLen (n + 1) := by
        by_cases hn0 : n = 0
        · subst hn0; rw [bitLen.eq_1]; simp
        · obtain ⟨_, hlo, _⟩ := bitLen_bounds_pos (show 1 ≤ n by omega)
          obtain ⟨_, _, hhi⟩ := bitLen_bounds_pos (show 1 ≤ n + 1 by omega)
          refine Classical.byContradiction fun hgt => ?_
          have hle : bitLen (n + 1) ≤ bitLen n - 1 := by omega
          have hpow_m : forall {a b : Nat}, a ≤ b -> 2 ^ a ≤ 2 ^ b := by
            intro a b hab; induction b with
            | zero =>
              have ha0 : a = 0 := by omega
              rw [ha0]; exact Nat.le_refl _
            | succ b ih =>
              by_cases hab' : a = b + 1
              · rw [hab']; exact Nat.le_refl _
              · have := ih (by omega); rw [Nat.pow_succ]; omega
          have := hpow_m hle; omega
      simp only [Nat.add_sub_cancel]; omega

/-! ### 3. Two-query Boolean combinator `pairOpMachine` in `O(T1 n + T2 n)` steps -/

/-- Bit-to-Nat `0`/`1` helper reducing definitionally by `rfl` on `false` and `true`. -/
abbrev b2n : Bool -> Nat
  | false => 0
  | true => 1

/-- Common work-alphabet size `max M1.s M2.s + 3` for `pairOpMachine`. -/
abbrev pairW (M1 M2 : Machine) : Nat := max M1.s M2.s + 3

theorem pairW_ge_three (M1 M2 : Machine) : 3 ≤ pairW M1 M2 := by unfold pairW; omega

theorem le_pairW_left (M1 M2 : Machine) : M1.s + 3 ≤ pairW M1 M2 := by unfold pairW; omega

theorem le_pairW_right (M1 M2 : Machine) : M2.s + 3 ≤ pairW M1 M2 := by unfold pairW; omega

/-- Pack `(orig, isOrig, work)` into an active visited tape symbol `>= 3`. -/
def encPairSym {W : Nat} (orig : Fin 3) (isOrig : Bool) (work : Fin W) : Fin (6 * W + 3) :=
  ⟨3 + orig.val + 3 * (b2n isOrig + 2 * work.val),
   by have := orig.isLt; have := work.isLt; cases isOrig <;> simp only [b2n] <;> omega⟩

/-- Decode a symbol in `Fin (6 * W + 3)` into `(orig, isOrig, work, visited)`. -/
def decPairSym {W : Nat} (hW : 3 ≤ W) (sym : Fin (6 * W + 3)) : Fin 3 × Bool × Fin W × Bool :=
  if hlt : sym.val < 3 then
    (⟨sym.val, hlt⟩, false, ⟨sym.val, by omega⟩, false)
  else
    let u := sym.val - 3
    let orig : Fin 3 := ⟨u % 3, by omega⟩
    let u1 := u / 3
    let isOrig : Bool := decide (u1 % 2 = 1)
    let work : Fin W := ⟨u1 / 2, by have := sym.isLt; omega⟩
    (orig, isOrig, work, true)

private theorem dec_encPairSym {W : Nat} (hW : 3 ≤ W) (orig : Fin 3) (isOrig : Bool) (work : Fin W) :
    decPairSym hW (encPairSym orig isOrig work) = (orig, isOrig, work, true) := by
  have ho_lt := orig.isLt
  have hw_lt := work.isLt
  unfold decPairSym encPairSym
  cases isOrig
  · dsimp only [b2n]
    have hge : ¬ (3 + orig.val + 3 * (0 + 2 * work.val) < 3) := by omega
    rw [dite_eq_right hge]
    refine Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext ?_ (Prod.ext (Fin.ext (by dsimp only; omega)) rfl))
    exact decide_eq_false (by omega)
  · dsimp only [b2n]
    have hge : ¬ (3 + orig.val + 3 * (1 + 2 * work.val) < 3) := by omega
    rw [dite_eq_right hge]
    refine Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext ?_ (Prod.ext (Fin.ext (by dsimp only; omega)) rfl))
    exact decide_eq_true (by omega)

/-- Contiguous-visited-span two-query combinator (`s := 6 * pairW M1 M2`): runs `M1` while
preserving the original input track on visited cells, sweeps `[Lf .. Rf]` back to origin `0`, runs `M2`,
and halts with `op b1 b2` in at most `6 * T1 n + T2 n + 6` steps. -/
abbrev pairOpMachine (op : Bool -> Bool -> Bool) (M1 M2 : Machine) : Machine where
  q := M1.q + 7 + 2 * (M2.q + 1)
  s := 6 * pairW M1 M2
  δ := fun p sym =>
    match decPairSym (pairW_ge_three M1 M2) sym with
    | (orig, isOrig, work, vis) =>
      if h0 : p.val = 0 then
        .inr (⟨1, by omega⟩, encPairSym orig true ⟨orig.val, by have := orig.isLt; have := pairW_ge_three M1 M2; omega⟩, .stay)
      else if h1 : p.val < M1.q + 2 then
        let w1 : Fin (M1.s + 3) := if hw : work.val < M1.s + 3 then ⟨work.val, hw⟩ else ⟨0, by omega⟩
        match M1.δ ⟨p.val - 1, by omega⟩ w1 with
        | .inl b1 => .inr (⟨M1.q + 2 + b2n b1, by cases b1 <;> simp only [b2n] <;> omega⟩, encPairSym orig isOrig work, .stay)
        | .inr (p', a', d) =>
            .inr (⟨1 + p'.val, by have := p'.isLt; omega⟩,
                  encPairSym orig isOrig ⟨a'.val, by have := a'.isLt; have := le_pairW_left M1 M2; omega⟩, d)
      else if h2 : p.val < M1.q + 4 then
        if !vis then .inr (⟨M1.q + 4 + (p.val - (M1.q + 2)), by omega⟩, sym, .left)
        else .inr (p, sym, .right)
      else if h3 : p.val < M1.q + 6 then
        if !vis then .inr (⟨M1.q + 6 + (p.val - (M1.q + 4)), by omega⟩, sym, .right)
        else .inr (p, encPairSym orig isOrig ⟨orig.val, by have := orig.isLt; have := pairW_ge_three M1 M2; omega⟩, .left)
      else if h4 : p.val < M1.q + 8 then
        if isOrig then
          .inr (⟨M1.q + 8 + (p.val - (M1.q + 6)) * (M2.q + 1), by
            have hb : p.val - (M1.q + 6) = 0 ∨ p.val - (M1.q + 6) = 1 := by omega
            rcases hb with h | h <;> rw [h] <;> omega⟩, sym, .stay)
        else .inr (p, sym, .right)
      else
        let rem := p.val - (M1.q + 8)
        let b1 : Bool := decide (M2.q + 1 ≤ rem)
        let pm2 : Fin (M2.q + 1) := ⟨rem % (M2.q + 1), Nat.mod_lt _ (by omega)⟩
        let w2 : Fin (M2.s + 3) := if hw : work.val < M2.s + 3 then ⟨work.val, hw⟩ else ⟨0, by omega⟩
        match M2.δ pm2 w2 with
        | .inl b2 => .inl (op b1 b2)
        | .inr (p', a', d) =>
            .inr (⟨M1.q + 8 + b2n b1 * (M2.q + 1) + p'.val,
                  by have := p'.isLt; cases b1 <;> simp only [b2n] <;> omega⟩,
                  encPairSym orig isOrig ⟨a'.val, by have := a'.isLt; have := le_pairW_right M1 M2; omega⟩, d)

private def pairSt (op : Bool -> Bool -> Bool) (M1 M2 : Machine) (k : Nat)
    (hk : k < M1.q + 7 + 2 * (M2.q + 1) + 1) : Fin ((pairOpMachine op M1 M2).q + 1) := ⟨k, hk⟩

private theorem exists_exact_halt {M : Machine} {n : Nat} : forall {T : Nat} {b : Bool},
    M.run n T = .inl b -> exists (t0 : Nat) (c0 : Cfg M), t0 < T ∧ M.run n t0 = .inr c0 ∧ c0.step = .inl b
  | 0, _, h => nomatch h
  | t + 1, b, h => by
      rw [Machine.run] at h
      cases hrt : M.run n t with
      | inl b' =>
        rw [hrt] at h; injection h with hbb; subst hbb
        obtain ⟨t0, c0, hlt, hr0, hs0⟩ := exists_exact_halt hrt
        exact ⟨t0, c0, by omega, hr0, hs0⟩
      | inr c0 =>
        rw [hrt] at h; exact ⟨t, c0, by omega, hrt, h⟩

/-- **Two-Query Boolean Combinator Theorem (`computes_pairOpMachine`):**
for any Boolean operation `op` and machines `M1`, `M2` computing `f1`, `f2` in times `T1`, `T2`,
`pairOpMachine op M1 M2` computes `fun n => op (f1 n) (f2 n)` within `6 * T1 n + T2 n + 6` steps. -/
theorem computes_pairOpMachine (op : Bool -> Bool -> Bool)
    {M1 M2 : Machine} {f1 f2 : Nat -> Bool} {T1 T2 : Nat -> Nat}
    (h1 : Computes M1 f1 T1) (h2 : Computes M2 f2 T2) :
    Computes (pairOpMachine op M1 M2) (fun n => op (f1 n) (f2 n))
      (fun n => 6 * T1 n + T2 n + 6) := by
  intro n
  let PM := pairOpMachine op M1 M2
  have hW : 3 ≤ pairW M1 M2 := pairW_ge_three M1 M2
  have hw1L : M1.s + 3 ≤ pairW M1 M2 := le_pairW_left M1 M2
  have hw2R : M2.s + 3 ≤ pairW M1 M2 := le_pairW_right M1 M2
  let rawOrig (i : Int) : Fin 3 :=
    if 0 ≤ i ∧ 2 ^ i.toNat ≤ n then (if n.testBit i.toNat then ⟨2, by omega⟩ else ⟨1, by omega⟩) else ⟨0, by omega⟩
  have hinit_PM : forall i : Int, (PM.init n).tape i = ⟨(rawOrig i).val, by have := (rawOrig i).isLt; omega⟩ := by
    intro i; apply Fin.ext; dsimp only [Machine.init, rawOrig]
    split
    · split <;> rfl
    · rfl
  have hinit_M1 : forall i : Int, (M1.init n).tape i = ⟨(rawOrig i).val, by have := (rawOrig i).isLt; omega⟩ := by
    intro i; apply Fin.ext; dsimp only [Machine.init, rawOrig]
    split
    · split <;> rfl
    · rfl
  have hinit_M2 : forall i : Int, (M2.init n).tape i = ⟨(rawOrig i).val, by have := (rawOrig i).isLt; omega⟩ := by
    intro i; apply Fin.ext; dsimp only [Machine.init, rawOrig]
    split
    · split <;> rfl
    · rfl
  let GoodTape (L R : Int) (wView : Int -> Fin (pairW M1 M2)) (tp : Int -> Fin (6 * pairW M1 M2 + 3)) : Prop :=
    forall i : Int,
      (decPairSym hW (tp i)).1 = rawOrig i ∧
      (decPairSym hW (tp i)).2.1 = decide (i = 0) ∧
      (decPairSym hW (tp i)).2.2.1 = wView i ∧
      (decPairSym hW (tp i)).2.2.2 = decide (L ≤ i ∧ i ≤ R)
  let wInit1 : Int -> Fin (pairW M1 M2) := fun i => ⟨((M1.init n).tape i).val, by have := ((M1.init n).tape i).isLt; omega⟩
  let tp0 : Int -> Fin (6 * pairW M1 M2 + 3) := fun i =>
    if i = 0 then encPairSym (rawOrig 0) true ⟨(rawOrig 0).val, by have := (rawOrig 0).isLt; omega⟩ else (PM.init n).tape i
  have hr_step0 : runFrom (PM.init n) 1 = Sum.inr ⟨pairSt op M1 M2 1 (by omega), 0, tp0⟩ := by
    have hinit_cfg : PM.init n = ⟨pairSt op M1 M2 0 (by omega), 0, (PM.init n).tape⟩ := rfl
    have hd0 : decPairSym hW ((PM.init n).tape 0) =
        (rawOrig 0, false, ⟨(rawOrig 0).val, by have := (rawOrig 0).isLt; omega⟩, false) := by
      rw [hinit_PM 0]; unfold decPairSym; rw [dite_eq_left (rawOrig 0).isLt]
    rw [runFrom_one, hinit_cfg]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]
    rw [dite_eq_left rfl, hd0]; simp only [Move.apply]; exact cfg_inr_eq rfl rfl rfl
  have hgood0 : GoodTape 0 0 wInit1 tp0 := by
    intro i; dsimp only [tp0]
    by_cases hi0 : i = 0
    · subst hi0; rw [ite_eq_left rfl, dec_encPairSym]
      refine ⟨rfl, (decide_eq_true rfl).symm, ?_, (decide_eq_true ⟨Int.le_refl 0, Int.le_refl 0⟩).symm⟩
      apply Fin.ext; dsimp only [wInit1]; rw [hinit_M1 0]
    · rw [ite_eq_right hi0]
      have hd : decPairSym hW ((PM.init n).tape i) =
          (rawOrig i, false, ⟨(rawOrig i).val, by have := (rawOrig i).isLt; omega⟩, false) := by
        rw [hinit_PM i]; unfold decPairSym; rw [dite_eq_left (rawOrig i).isLt]
      rw [hd, show decide (i = 0) = false from decide_eq_false hi0,
          show decide ((0 : Int) ≤ i ∧ i ≤ 0) = false from decide_eq_false (by omega)]
      refine ⟨rfl, rfl, ?_, rfl⟩
      apply Fin.ext; dsimp only [wInit1]; rw [hinit_M1 i]
  obtain ⟨t0, c0, ht0_lt, hrun_t0, hhalt_c0⟩ := exists_exact_halt (h1 n)
  have hsim1 : forall s : Nat, s ≤ t0 -> forall c : Cfg M1, M1.run n s = .inr c ->
      exists (L R : Int) (tp : Int -> Fin (6 * pairW M1 M2 + 3)),
        runFrom (M := PM) ⟨pairSt op M1 M2 1 (by omega), 0, tp0⟩ s =
          Sum.inr ⟨pairSt op M1 M2 (1 + c.state.val) (by have := c.state.isLt; omega), c.head, tp⟩ ∧
        L ≤ 0 ∧ 0 ≤ R ∧ L - 1 ≤ c.head ∧ c.head ≤ R + 1 ∧ R - L ≤ (s : Int) ∧
        GoodTape L R (fun i => ⟨(c.tape i).val, by have := (c.tape i).isLt; omega⟩) tp := by
    intro s hs; induction s with
    | zero =>
      intro c hc; injection hc with hci; subst hci
      have hh_init : (M1.init n).head = 0 := rfl
      exact ⟨0, 0, tp0, rfl, by omega, by omega, by omega, by omega, by omega, hgood0⟩
    | succ s ih =>
      intro c' hc'; rw [Machine.run] at hc'
      cases hrs : M1.run n s with
      | inl _ => rw [hrs] at hc'; nomatch hc'
      | inr c =>
        rw [hrs] at hc'
        obtain ⟨L, R, tp, hr_s, hL0, h0R, hhL, hhR, hspan, hgood⟩ := ih (by omega) c hrs
        dsimp only [Cfg.step] at hc'
        cases hδ1 : M1.δ c.state (c.tape c.head) with
        | inl _ => rw [hδ1] at hc'; nomatch hc'
        | inr pad =>
          rcases pad with ⟨p', a', mv⟩; rw [hδ1] at hc'; injection hc' with hcc'; subst hcc'
          let tp1_nxt : Int -> Fin (6 * pairW M1 M2 + 3) := fun i =>
            if i = c.head then encPairSym (rawOrig c.head) (decide (c.head = 0)) ⟨a'.val, by have := a'.isLt; omega⟩ else tp i
          refine ⟨min L c.head, max R c.head, tp1_nxt, ?_, by omega, by omega, ?_, ?_, by omega, ?_⟩
          · rw [runFrom, hr_s]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]
            obtain ⟨ho, his, hw, hvis⟩ := hgood c.head
            have hd_eq : decPairSym hW (tp c.head) =
                (rawOrig c.head, decide (c.head = 0),
                 ⟨(c.tape c.head).val, by have := (c.tape c.head).isLt; omega⟩,
                 decide (L ≤ c.head ∧ c.head ≤ R)) := Prod.ext ho (Prod.ext his (Prod.ext hw hvis))
            rw [hd_eq]; dsimp only
            have hp0 : ¬ (1 + c.state.val = 0) := by omega
            have hpb : 1 + c.state.val < M1.q + 2 := by have := c.state.isLt; omega
            rw [dite_eq_right hp0, dite_eq_left hpb]
            have hw1 : (if hw : (c.tape c.head).val < M1.s + 3 then ⟨(c.tape c.head).val, hw⟩ else ⟨0, by omega⟩) = c.tape c.head :=
              dite_eq_left (c.tape c.head).isLt
            have hp1 : (⟨1 + c.state.val - 1, by omega⟩ : Fin (M1.q + 1)) = c.state := Fin.ext (by dsimp only; omega)
            rw [hw1, hp1, hδ1]
          · dsimp only; have := tr_move_bounds mv c.head; omega
          · dsimp only; have := tr_move_bounds mv c.head; omega
          · intro i; dsimp only [tp1_nxt]
            by_cases hi : i = c.head
            · subst hi; rw [ite_eq_left rfl, dec_encPairSym]
              exact ⟨rfl, rfl, Fin.ext (by dsimp only; rw [ite_eq_left rfl]), (decide_eq_true ⟨by omega, by omega⟩).symm⟩
            · simp only [hi, ↓reduceIte]
              obtain ⟨ho, his, hw, hvis⟩ := hgood i
              refine ⟨ho, his, hw, ?_⟩; rw [hvis]
              have heqv : (L ≤ i ∧ i ≤ R) ↔ (min L c.head ≤ i ∧ i ≤ max R c.head) := by omega
              by_cases hl : L ≤ i ∧ i ≤ R
              · rw [decide_eq_true hl, decide_eq_true (heqv.mp hl)]
              · rw [decide_eq_false hl, decide_eq_false (fun h => hl (heqv.mpr h))]
  obtain ⟨L0, R0, tp_t0, hr_t0, hL0, h0R, hhL0, hhR0, hspan0, hgood_t0⟩ := hsim1 t0 (Nat.le_refl t0) c0 hrun_t0
  have hδ_halt : M1.δ c0.state (c0.tape c0.head) = .inl (f1 n) := by
    have h1n := h1 n
    have hrun_t0_1 : M1.run n (t0 + 1) = .inl (f1 n) := by
      have hb_eq : M1.run n (t0 + 1) = c0.step := by rw [Machine.run, hrun_t0]
      cases hval : c0.step with
      | inl b =>
        have h1' : M1.run n (t0 + 1) = .inl b := hb_eq.trans hval
        rw [run_halted_unique h1' h1n] at h1'; exact h1'
      | inr _ => rw [hval] at hhalt_c0; nomatch hhalt_c0
    rw [Machine.run, hrun_t0] at hrun_t0_1; dsimp only [Cfg.step] at hrun_t0_1
    cases hδ : M1.δ c0.state (c0.tape c0.head) with
    | inl b => rw [hδ] at hrun_t0_1; injection hrun_t0_1 with hbb; subst hbb; rfl
    | inr _ => rw [hδ] at hrun_t0_1; nomatch hrun_t0_1
  let Lf := min L0 c0.head
  let Rf := max R0 c0.head
  have hLf_def : Lf = min L0 c0.head := rfl
  have hRf_def : Rf = max R0 c0.head := rfl
  let wf : Int -> Fin (pairW M1 M2) := fun i => ⟨(c0.tape i).val, by have := (c0.tape i).isLt; omega⟩
  let b1Idx : Nat := b2n (f1 n)
  have hb1_def : b1Idx = b2n (f1 n) := rfl
  have hb1_lt : b1Idx < 2 := by rw [hb1_def]; cases f1 n <;> simp only [b2n] <;> omega
  let tpf : Int -> Fin (6 * pairW M1 M2 + 3) := fun i =>
    if i = c0.head then encPairSym (rawOrig c0.head) (decide (c0.head = 0)) (wf c0.head) else tp_t0 i
  have hr_halt : runFrom (M := PM) ⟨pairSt op M1 M2 1 (by omega), 0, tp0⟩ (t0 + 1) =
      Sum.inr ⟨pairSt op M1 M2 (M1.q + 2 + b1Idx) (by omega), c0.head, tpf⟩ := by
    rw [runFrom, hr_t0]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]
    obtain ⟨ho, his, hw, hvis⟩ := hgood_t0 c0.head
    have hd_eq : decPairSym hW (tp_t0 c0.head) =
        (rawOrig c0.head, decide (c0.head = 0), wf c0.head, decide (L0 ≤ c0.head ∧ c0.head ≤ R0)) :=
      Prod.ext ho (Prod.ext his (Prod.ext hw hvis))
    rw [hd_eq]; dsimp only
    have hp0 : ¬ (1 + c0.state.val = 0) := by omega
    have hpb : 1 + c0.state.val < M1.q + 2 := by have := c0.state.isLt; omega
    rw [dite_eq_right hp0, dite_eq_left hpb]
    have hw1 : (if hw : (wf c0.head).val < M1.s + 3 then ⟨(wf c0.head).val, hw⟩ else ⟨0, by omega⟩) = c0.tape c0.head :=
      dite_eq_left (c0.tape c0.head).isLt
    have hp1 : (⟨1 + c0.state.val - 1, by omega⟩ : Fin (M1.q + 1)) = c0.state := Fin.ext (by dsimp only; omega)
    rw [hw1, hp1, hδ_halt]; rfl
  have hgood_f : GoodTape Lf Rf wf tpf := by
    intro i; dsimp only [tpf]
    by_cases hi : i = c0.head
    · subst hi; rw [ite_eq_left rfl, dec_encPairSym]
      exact ⟨rfl, rfl, rfl, (decide_eq_true ⟨by omega, by omega⟩).symm⟩
    · simp only [hi, ↓reduceIte]
      obtain ⟨ho, his, hw, hvis⟩ := hgood_t0 i
      refine ⟨ho, his, hw, ?_⟩; rw [hvis]
      have heqv : (L0 ≤ i ∧ i ≤ R0) ↔ (Lf ≤ i ∧ i ≤ Rf) := by omega
      by_cases hl : L0 ≤ i ∧ i ≤ R0
      · rw [decide_eq_true hl, decide_eq_true (heqv.mp hl)]
      · rw [decide_eq_false hl, decide_eq_false (fun h => hl (heqv.mpr h))]
  let dR : Nat := (Rf + 1 - c0.head).toNat
  have hdR_def : dR = (Rf + 1 - c0.head).toNat := rfl
  have hsweepR : runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 2 + b1Idx) (by omega), c0.head, tpf⟩ (dR + 1) =
      Sum.inr ⟨pairSt op M1 M2 (M1.q + 4 + b1Idx) (by omega), Rf, tpf⟩ := by
    have hwalkR : forall m : Nat, m ≤ dR ->
        runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 2 + b1Idx) (by omega), Rf + 1 - (m : Int), tpf⟩ (m + 1) =
        Sum.inr ⟨pairSt op M1 M2 (M1.q + 4 + b1Idx) (by omega), Rf, tpf⟩ := by
      intro m hm; induction m with
      | zero =>
        have heh : Rf + 1 - ((0 : Nat) : Int) = Rf + 1 := by omega
        obtain ⟨ho, his, hw, hvis⟩ := hgood_f (Rf + 1)
        have hd_eq : decPairSym hW (tpf (Rf + 1)) =
            (rawOrig (Rf + 1), decide (Rf + 1 = 0), wf (Rf + 1), false) := by
          rw [decide_eq_false (by omega)] at hvis; exact Prod.ext ho (Prod.ext his (Prod.ext hw hvis))
        rw [heh, Nat.zero_add, runFrom_one]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]
        rw [hd_eq]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        simp only [Bool.not_false, ↓reduceIte, Move.apply, tape_noop]
        exact cfg_inr_eq (by dsimp only [pairSt]; omega) (by dsimp only; omega) rfl
      | succ k ih =>
        let pos : Int := Rf + 1 - ((k + 1 : Nat) : Int)
        have hpos_def : pos = Rf + 1 - ((k + 1 : Nat) : Int) := rfl
        have hpos : Lf ≤ pos ∧ pos ≤ Rf := ⟨by omega, by omega⟩
        obtain ⟨ho, his, hw, hvis⟩ := hgood_f pos
        have hd_eq : decPairSym hW (tpf pos) = (rawOrig pos, decide (pos = 0), wf pos, true) := by
          rw [decide_eq_true hpos] at hvis; exact Prod.ext ho (Prod.ext his (Prod.ext hw hvis))
        have hs1 : runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 2 + b1Idx) (by omega), pos, tpf⟩ 1 =
            Sum.inr ⟨pairSt op M1 M2 (M1.q + 2 + b1Idx) (by omega), Rf + 1 - (k : Int), tpf⟩ := by
          rw [runFrom_one]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]; rw [hd_eq]; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Move.apply]
          exact cfg_inr_eq rfl (by dsimp only; omega) (tape_noop tpf pos)
        rw [show k + 1 + 1 = 1 + (k + 1) by omega, runFrom_chain hs1]
        exact ih (by omega)
    have he_c0 : Rf + 1 - (dR : Int) = c0.head := by omega
    simpa [he_c0] using hwalkR dR (Nat.le_refl dR)
  let dSpan : Nat := (Rf - Lf + 1).toNat
  have hdSpan_def : dSpan = (Rf - Lf + 1).toNat := rfl
  let wOrig : Int -> Fin (pairW M1 M2) := fun i => ⟨(rawOrig i).val, by have := (rawOrig i).isLt; omega⟩
  have hsweepL : exists tp_clean,
      runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 4 + b1Idx) (by omega), Rf, tpf⟩ (dSpan + 1) =
        Sum.inr ⟨pairSt op M1 M2 (M1.q + 6 + b1Idx) (by omega), Lf, tp_clean⟩ ∧
      GoodTape Lf Rf wOrig tp_clean := by
    have hwalkL : forall m : Nat, m ≤ dSpan -> forall tp_cur : Int -> Fin (6 * pairW M1 M2 + 3),
        GoodTape Lf Rf (fun i => if Lf - 1 + (m : Int) < i then wOrig i else wf i) tp_cur ->
        exists tp_end,
          runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 4 + b1Idx) (by omega), Lf - 1 + (m : Int), tp_cur⟩ (m + 1) =
            Sum.inr ⟨pairSt op M1 M2 (M1.q + 6 + b1Idx) (by omega), Lf, tp_end⟩ ∧
          GoodTape Lf Rf wOrig tp_end := by
      intro m hm; induction m with
      | zero =>
        intro tp_cur hgc
        have heh : Lf - 1 + ((0 : Nat) : Int) = Lf - 1 := by omega
        obtain ⟨ho, his, _, hvis⟩ := hgc (Lf - 1)
        have hd_eq : decPairSym hW (tp_cur (Lf - 1)) =
            (rawOrig (Lf - 1), decide (Lf - 1 = 0), (decPairSym hW (tp_cur (Lf - 1))).2.2.1, false) := by
          rw [decide_eq_false (by omega)] at hvis; exact Prod.ext ho (Prod.ext his (Prod.ext rfl hvis))
        refine ⟨tp_cur, ?_, ?_⟩
        · rw [heh, Nat.zero_add, runFrom_one]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]
          rw [hd_eq]; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          simp only [Bool.not_false, ↓reduceIte, Move.apply, tape_noop]
          exact cfg_inr_eq (by dsimp only [pairSt]; omega) (by dsimp only; omega) rfl
        · intro i; obtain ⟨o1, s1, w1, v1⟩ := hgc i
          refine ⟨o1, s1, ?_, v1⟩; dsimp only at w1
          by_cases hmem : Lf ≤ i ∧ i ≤ Rf
          · rw [ite_eq_left (by omega)] at w1; exact w1
          · have hv0 : (tp_cur i).val < 3 := Classical.byContradiction fun hge => by
              unfold decPairSym at v1; rw [dite_eq_right hge] at v1; simp at v1; omega
            have ho_val : (rawOrig i).val = (tp_cur i).val := by
              unfold decPairSym at o1; rw [dite_eq_left hv0] at o1; exact (congrArg Fin.val o1).symm
            unfold decPairSym; rw [dite_eq_left hv0]; dsimp only; exact Fin.ext ho_val.symm
      | succ k ih =>
        intro tp_cur hgc
        let pos : Int := Lf - 1 + ((k + 1 : Nat) : Int)
        have hpos_def : pos = Lf - 1 + ((k + 1 : Nat) : Int) := rfl
        have hpos : Lf ≤ pos ∧ pos ≤ Rf := ⟨by omega, by omega⟩
        obtain ⟨ho, his, _, hvis⟩ := hgc pos
        have hd_eq : decPairSym hW (tp_cur pos) = (rawOrig pos, decide (pos = 0), (decPairSym hW (tp_cur pos)).2.2.1, true) := by
          rw [decide_eq_true hpos] at hvis; exact Prod.ext ho (Prod.ext his (Prod.ext rfl hvis))
        let tp_nxt : Int -> Fin (6 * pairW M1 M2 + 3) := fun i =>
          if i = pos then encPairSym (rawOrig pos) (decide (pos = 0)) (wOrig pos) else tp_cur i
        have hs1 : runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 4 + b1Idx) (by omega), pos, tp_cur⟩ 1 =
            Sum.inr ⟨pairSt op M1 M2 (M1.q + 4 + b1Idx) (by omega), Lf - 1 + (k : Int), tp_nxt⟩ := by
          rw [runFrom_one]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]; rw [hd_eq]; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Move.apply]
          exact cfg_inr_eq rfl (by dsimp only; omega) rfl
        have hgc_nxt : GoodTape Lf Rf (fun i => if Lf - 1 + (k : Int) < i then wOrig i else wf i) tp_nxt := by
          intro i; dsimp only [tp_nxt]
          by_cases hip : i = pos
          · subst hip; rw [ite_eq_left rfl, dec_encPairSym]
            rw [ite_eq_left (show Lf - 1 + (k : Int) < pos by omega)]
            exact ⟨rfl, rfl, rfl, (decide_eq_true hpos).symm⟩
          · simp only [hip, ↓reduceIte]
            obtain ⟨o1, s1, w1, v1⟩ := hgc i
            refine ⟨o1, s1, ?_, v1⟩; dsimp only at w1 ⊢; rw [w1]
            by_cases hgt : Lf - 1 + ((k + 1 : Nat) : Int) < i
            · rw [ite_eq_left hgt, ite_eq_left (by omega)]
            · rw [ite_eq_right hgt, ite_eq_right (by omega)]
        obtain ⟨tp_end, hr_end, hg_end⟩ := ih (by omega) tp_nxt hgc_nxt
        refine ⟨tp_end, ?_, hg_end⟩
        rw [show k + 1 + 1 = 1 + (k + 1) by omega, runFrom_chain hs1]; exact hr_end
    have he_Rf : Lf - 1 + (dSpan : Int) = Rf := by omega
    have hgc_start : GoodTape Lf Rf (fun i => if Lf - 1 + (dSpan : Int) < i then wOrig i else wf i) tpf := by
      intro i; obtain ⟨o1, s1, w1, v1⟩ := hgood_f i
      refine ⟨o1, s1, ?_, v1⟩; dsimp only
      by_cases hgt : Lf - 1 + (dSpan : Int) < i
      · rw [ite_eq_left hgt]
        have hv0 : (tpf i).val < 3 := Classical.byContradiction fun hge => by
          unfold decPairSym at v1; rw [dite_eq_right hge] at v1; simp at v1; omega
        have ho_val : (rawOrig i).val = (tpf i).val := by
          unfold decPairSym at o1; rw [dite_eq_left hv0] at o1; exact (congrArg Fin.val o1).symm
        unfold decPairSym; rw [dite_eq_left hv0]; dsimp only; exact Fin.ext ho_val.symm
      · rw [ite_eq_right hgt]; exact w1
    simpa [he_Rf] using hwalkL dSpan (Nat.le_refl dSpan) tpf hgc_start
  obtain ⟨tp_clean, hr_sweepL, hgood_clean⟩ := hsweepL
  let dOrig : Nat := (-Lf).toNat
  have hdOrig_def : dOrig = (-Lf).toNat := rfl
  have hb1_mul_le : b1Idx * (M2.q + 1) ≤ M2.q + 1 := by rw [hb1_def]; cases f1 n <;> simp [b2n]
  have hseek0 : runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 6 + b1Idx) (by omega), Lf, tp_clean⟩ (dOrig + 1) =
      Sum.inr ⟨pairSt op M1 M2 (M1.q + 8 + b1Idx * (M2.q + 1)) (by omega), 0, tp_clean⟩ := by
    have hwalk0 : forall m : Nat, m ≤ dOrig ->
        runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 6 + b1Idx) (by omega), -(m : Int), tp_clean⟩ (m + 1) =
        Sum.inr ⟨pairSt op M1 M2 (M1.q + 8 + b1Idx * (M2.q + 1)) (by omega), 0, tp_clean⟩ := by
      intro m hm; induction m with
      | zero =>
        have he0 : -((0 : Nat) : Int) = 0 := by omega
        obtain ⟨ho, his, hw, _⟩ := hgood_clean 0
        have hd_eq : decPairSym hW (tp_clean 0) = (rawOrig 0, true, wOrig 0, (decPairSym hW (tp_clean 0)).2.2.2) :=
          Prod.ext ho (Prod.ext his (Prod.ext hw rfl))
        rw [he0, Nat.zero_add, runFrom_one]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]
        rw [hd_eq]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        simp only [↓reduceIte, Move.apply, tape_noop]
        exact cfg_inr_eq (by dsimp only [pairSt]; rw [show M1.q + 6 + b1Idx - (M1.q + 6) = b1Idx by omega]) rfl rfl
      | succ k ih =>
        let pos : Int := -((k + 1 : Nat) : Int)
        have hpos_def : pos = -((k + 1 : Nat) : Int) := rfl
        obtain ⟨ho, his, hw, _⟩ := hgood_clean pos
        have hd_eq : decPairSym hW (tp_clean pos) = (rawOrig pos, false, wOrig pos, (decPairSym hW (tp_clean pos)).2.2.2) := by
          rw [decide_eq_false (by omega)] at his; exact Prod.ext ho (Prod.ext his (Prod.ext hw rfl))
        have hs1 : runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 6 + b1Idx) (by omega), pos, tp_clean⟩ 1 =
            Sum.inr ⟨pairSt op M1 M2 (M1.q + 6 + b1Idx) (by omega), -(k : Int), tp_clean⟩ := by
          rw [runFrom_one]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]; rw [hd_eq]; dsimp only
          rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte, Move.apply]
          exact cfg_inr_eq rfl (by dsimp only; omega) (tape_noop tp_clean pos)
        rw [show k + 1 + 1 = 1 + (k + 1) by omega, runFrom_chain hs1]; exact ih (by omega)
    have he_Lf : -(dOrig : Int) = Lf := by omega
    simpa [he_Lf] using hwalk0 dOrig (Nat.le_refl dOrig)
  obtain ⟨t2_0, c2_0, ht2_lt, hrun2_t0, hhalt_c2⟩ := exists_exact_halt (h2 n)
  have hδ2_halt : M2.δ c2_0.state (c2_0.tape c2_0.head) = .inl (f2 n) := by
    have h2n := h2 n
    have hrun2_1 : M2.run n (t2_0 + 1) = .inl (f2 n) := by
      have hb_eq : M2.run n (t2_0 + 1) = c2_0.step := by rw [Machine.run, hrun2_t0]
      cases hval : c2_0.step with
      | inl b =>
        have h1' : M2.run n (t2_0 + 1) = .inl b := hb_eq.trans hval
        rw [run_halted_unique h1' h2n] at h1'; exact h1'
      | inr _ => rw [hval] at hhalt_c2; nomatch hhalt_c2
    rw [Machine.run, hrun2_t0] at hrun2_1; dsimp only [Cfg.step] at hrun2_1
    cases hδ : M2.δ c2_0.state (c2_0.tape c2_0.head) with
    | inl b => rw [hδ] at hrun2_1; injection hrun2_1 with hbb; subst hbb; rfl
    | inr _ => rw [hδ] at hrun2_1; nomatch hrun2_1
  let WorkAgree (c2 : Cfg M2) (tp : Int -> Fin (6 * pairW M1 M2 + 3)) : Prop :=
    forall i : Int, (decPairSym hW (tp i)).1 = rawOrig i ∧
      (decPairSym hW (tp i)).2.2.1 = ⟨(c2.tape i).val, by have := (c2.tape i).isLt; omega⟩
  have hsim2 : forall s : Nat, s ≤ t2_0 -> forall c2 : Cfg M2, M2.run n s = .inr c2 ->
      exists tp2, runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 8 + b1Idx * (M2.q + 1)) (by omega), 0, tp_clean⟩ s =
        Sum.inr ⟨pairSt op M1 M2 (M1.q + 8 + b1Idx * (M2.q + 1) + c2.state.val) (by have := c2.state.isLt; omega), c2.head, tp2⟩ ∧
      WorkAgree c2 tp2 := by
    intro s hs; induction s with
    | zero =>
      intro c2 hc2; injection hc2 with hci; subst hci
      refine ⟨tp_clean, rfl, fun i => ?_⟩
      obtain ⟨o1, _, w1, _⟩ := hgood_clean i
      refine ⟨o1, ?_⟩; rw [w1]; apply Fin.ext; dsimp only [wOrig]; rw [hinit_M2 i]
    | succ s ih =>
      intro c2' hc2'; rw [Machine.run] at hc2'
      cases hrs : M2.run n s with
      | inl _ => rw [hrs] at hc2'; nomatch hc2'
      | inr c2 =>
        rw [hrs] at hc2'
        obtain ⟨tp2, hr2, hwa⟩ := ih (by omega) c2 hrs
        dsimp only [Cfg.step] at hc2'
        cases hδ2 : M2.δ c2.state (c2.tape c2.head) with
        | inl _ => rw [hδ2] at hc2'; nomatch hc2'
        | inr pad =>
          rcases pad with ⟨p', a', mv⟩; rw [hδ2] at hc2'; injection hc2' with hcc; subst hcc
          obtain ⟨ho, hw⟩ := hwa c2.head
          rcases hdec : decPairSym hW (tp2 c2.head) with ⟨do0, ds0, dw0, dv0⟩
          have hdw : dw0 = ⟨(c2.tape c2.head).val, by have := (c2.tape c2.head).isLt; omega⟩ := by
            rw [hdec] at hw; exact hw
          let tp2_nxt : Int -> Fin (6 * pairW M1 M2 + 3) := fun i =>
            if i = c2.head then encPairSym do0 ds0 ⟨a'.val, by have := a'.isLt; omega⟩ else tp2 i
          refine ⟨tp2_nxt, ?_, ?_⟩
          · rw [runFrom, hr2]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]
            rw [hdec]; dsimp only
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
            have hrem_b1 : decide (M2.q + 1 ≤ M1.q + 8 + b1Idx * (M2.q + 1) + c2.state.val - (M1.q + 8)) = f1 n := by
              rw [hb1_def]; have := c2.state.isLt; cases f1 n <;> simp [b2n] <;> omega
            have hrem_mod : (⟨(M1.q + 8 + b1Idx * (M2.q + 1) + c2.state.val - (M1.q + 8)) % (M2.q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (M2.q + 1)) = c2.state := by
              apply Fin.ext; dsimp only; rw [hb1_def]; have := c2.state.isLt
              cases f1 n
              · simp only [b2n, Nat.zero_mul, Nat.add_zero]
                have he0 : M1.q + 8 + c2.state.val - (M1.q + 8) = c2.state.val := by omega
                rw [he0, Nat.mod_eq_of_lt c2.state.isLt]
              · simp only [b2n, Nat.one_mul]
                have he1 : M1.q + 8 + (M2.q + 1) + c2.state.val - (M1.q + 8) = c2.state.val + 1 * (M2.q + 1) := by omega
                rw [he1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c2.state.isLt]
            have hw2 : (if hw' : dw0.val < M2.s + 3 then ⟨dw0.val, hw'⟩ else ⟨0, by omega⟩) = c2.tape c2.head := by
              rw [hdw]; exact dite_eq_left (c2.tape c2.head).isLt
            rw [hrem_mod, hw2, hδ2]; dsimp only
            exact cfg_inr_eq (by dsimp only [pairSt]; rw [hrem_b1, hb1_def]) rfl rfl
          · intro i; dsimp only [tp2_nxt]
            by_cases hi : i = c2.head
            · subst hi; rw [ite_eq_left rfl, dec_encPairSym]
              rw [hdec] at ho; exact ⟨ho, Fin.ext (by dsimp only; rw [ite_eq_left rfl])⟩
            · rw [ite_eq_right hi]
              obtain ⟨ho_i, hw_i⟩ := hwa i
              refine ⟨ho_i, Fin.ext ?_⟩
              have hw_v : ((decPairSym hW (tp2 i)).2.2.1).val = (c2.tape i).val := congrArg Fin.val hw_i
              dsimp only; rw [hw_v, ite_eq_right hi]
  obtain ⟨tp2_f, hr2_t0, hwa_f⟩ := hsim2 t2_0 (Nat.le_refl t2_0) c2_0 hrun2_t0
  have hstep2_halt : runFrom (M := PM) ⟨pairSt op M1 M2 (M1.q + 8 + b1Idx * (M2.q + 1)) (by omega), 0, tp_clean⟩ (t2_0 + 1) =
      Sum.inl (op (f1 n) (f2 n)) := by
    rw [runFrom, hr2_t0]; dsimp only [Cfg.step, PM, pairOpMachine, pairSt]
    obtain ⟨_, hw⟩ := hwa_f c2_0.head
    rcases hdec : decPairSym hW (tp2_f c2_0.head) with ⟨do0, ds0, dw0, dv0⟩
    have hdw : dw0 = ⟨(c2_0.tape c2_0.head).val, by have := (c2_0.tape c2_0.head).isLt; omega⟩ := by rw [hdec] at hw; exact hw
    dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    have hrem_b1 : decide (M2.q + 1 ≤ M1.q + 8 + b1Idx * (M2.q + 1) + c2_0.state.val - (M1.q + 8)) = f1 n := by
      rw [hb1_def]; have := c2_0.state.isLt; cases f1 n <;> simp [b2n] <;> omega
    have hrem_mod : (⟨(M1.q + 8 + b1Idx * (M2.q + 1) + c2_0.state.val - (M1.q + 8)) % (M2.q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (M2.q + 1)) = c2_0.state := by
      apply Fin.ext; dsimp only; rw [hb1_def]; have := c2_0.state.isLt
      cases f1 n
      · simp only [b2n, Nat.zero_mul, Nat.add_zero]
        have he0 : M1.q + 8 + c2_0.state.val - (M1.q + 8) = c2_0.state.val := by omega
        rw [he0, Nat.mod_eq_of_lt c2_0.state.isLt]
      · simp only [b2n, Nat.one_mul]
        have he1 : M1.q + 8 + (M2.q + 1) + c2_0.state.val - (M1.q + 8) = c2_0.state.val + 1 * (M2.q + 1) := by omega
        rw [he1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c2_0.state.isLt]
    have hw2 : (if hw' : dw0.val < M2.s + 3 then ⟨dw0.val, hw'⟩ else ⟨0, by omega⟩) = c2_0.tape c2_0.head := by
      rw [hdw]; exact dite_eq_left (c2_0.tape c2_0.head).isLt
    rw [hrem_mod, hw2, hδ2_halt]; dsimp only; rw [hrem_b1]
  let tTotal := 1 + ((t0 + 1) + ((dR + 1) + ((dSpan + 1) + ((dOrig + 1) + (t2_0 + 1)))))
  have htTotal_def : tTotal = 1 + ((t0 + 1) + ((dR + 1) + ((dSpan + 1) + ((dOrig + 1) + (t2_0 + 1))))) := rfl
  have hrun_tot : PM.run n tTotal = .inl (op (f1 n) (f2 n)) := by
    rw [run_eq_runFrom, htTotal_def, runFrom_chain hr_step0, runFrom_chain hr_halt,
        runFrom_chain hsweepR, runFrom_chain hr_sweepL, runFrom_chain hseek0, hstep2_halt]
  have hle_tot : tTotal ≤ 6 * T1 n + T2 n + 6 := by omega
  have := Machine.run_add hrun_tot (6 * T1 n + T2 n + 6 - tTotal)
  rwa [Nat.add_sub_cancel' hle_tot] at this

/-! ### 4. Complexity-class invariance (`HardLinear`, `HardSublinear`, `HardRobust`) & P2/P3 reductions -/

/-- Parameterized forms of `Problem3`, `Problem3Verbal`, and `Problem3Robust` for any `f : Nat -> Bool`. -/
def HardLinear (f : Nat -> Bool) : Prop :=
  ¬ exists (M : Machine) (C : Nat), Computes M f fun n => C * (n + 1)

def HardSublinear (f : Nat -> Bool) : Prop :=
  ¬ exists (M : Machine) (T : Nat -> Nat), Computes M f T ∧ forall k, exists N, forall n, N ≤ n -> k * T n ≤ n

def HardRobust (f : Nat -> Bool) : Prop :=
  ¬ exists (M : Machine) (T : Nat -> Nat), Computes M f T ∧ forall k, exists N, forall n, N ≤ n -> T n ^ k ≤ n

private theorem sq_le_two_pow (d : Nat) : 5 ≤ d -> d * d ≤ 2 ^ d := by
  induction d with
  | zero => intro hd; omega
  | succ m ih =>
    intro hd
    by_cases h5 : 5 ≤ m
    · have ihm := ih h5
      have h2m : 2 * m + 1 ≤ m * m := by
        have : 3 * m ≤ m * m := Nat.mul_le_mul_right m (by omega); omega
      have he : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [he, Nat.pow_succ]; omega
    · have hm4 : m = 4 := by omega
      subst hm4; decide

private theorem pow_mono_left {a b : Nat} (hab : a ≤ b) : forall k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul (pow_mono_left hab k) hab

private theorem two_pow_mono {a b : Nat} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a = b + 1
    · subst he; exact Nat.le_refl _
    · have := ih (by omega); rw [Nat.pow_succ]; omega

private theorem poly_le_two_pow (k : Nat) : exists S : Nat, forall s : Nat, S ≤ s -> s ^ k ≤ 2 ^ s := by
  refine ⟨2 ^ (2 * k + 5), fun s hs => ?_⟩
  have hs1 : 1 ≤ s := by have := Nat.two_pow_pos (2 * k + 5); omega
  obtain ⟨hj1, hlo, hhi⟩ := bitLen_bounds_pos hs1
  have hj_gt : 2 * k + 5 < bitLen s := Classical.byContradiction fun hle => by
    have := two_pow_mono (show bitLen s ≤ 2 * k + 5 by omega); omega
  have hj_sq : bitLen s * k ≤ (bitLen s - 1) * (bitLen s - 1) := by
    have h1 : bitLen s ≤ 2 * (bitLen s - 1) := by omega
    have h2 : 2 * k ≤ bitLen s - 1 := by omega
    calc bitLen s * k ≤ (2 * (bitLen s - 1)) * k := Nat.mul_le_mul_right k h1
      _ = (bitLen s - 1) * (2 * k) := by rw [Nat.mul_comm 2 (bitLen s - 1), Nat.mul_assoc]
      _ ≤ (bitLen s - 1) * (bitLen s - 1) := Nat.mul_le_mul_left (bitLen s - 1) h2
  have hsq_pow := sq_le_two_pow (bitLen s - 1) (by omega)
  have hjk_s : bitLen s * k ≤ s := by omega
  have hs_le : s ^ k ≤ (2 ^ bitLen s) ^ k := pow_mono_left (by omega) k
  rw [← Nat.pow_mul] at hs_le
  exact Nat.le_trans hs_le (two_pow_mono hjk_s)

private theorem bitLen_littleO_linear (k : Nat) : exists N : Nat, forall n : Nat, N ≤ n -> k * (2 * bitLen n + 6) ≤ n := by
  obtain ⟨S, hS⟩ := poly_le_two_pow 2
  refine ⟨2 ^ (S + 3 * k + 12), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by have := Nat.two_pow_pos (S + 3 * k + 12); omega
  obtain ⟨hb1, hlo, hhi⟩ := bitLen_bounds_pos hn1
  have hb_gt : S + 3 * k + 12 < bitLen n := Classical.byContradiction fun hle => by
    have := two_pow_mono (show bitLen n ≤ S + 3 * k + 12 by omega); omega
  have hprod : k * (2 * bitLen n + 6) ≤ (bitLen n - 1) ^ 2 := by
    rw [Nat.pow_two]
    have h1 : 3 * k ≤ bitLen n - 1 := by omega
    have h2 : 2 * bitLen n + 6 ≤ 3 * (bitLen n - 1) := by omega
    calc k * (2 * bitLen n + 6) ≤ k * (3 * (bitLen n - 1)) := Nat.mul_le_mul_left k h2
      _ = (3 * k) * (bitLen n - 1) := by rw [← Nat.mul_assoc, Nat.mul_comm k 3]
      _ ≤ (bitLen n - 1) * (bitLen n - 1) := Nat.mul_le_mul_right _ h1
  exact Nat.le_trans hprod (Nat.le_trans (hS (bitLen n - 1) (by omega)) hlo)

private theorem bitLen_n_o1 (A B k : Nat) : exists N : Nat, forall n : Nat, N ≤ n -> (A * bitLen n + B) ^ k ≤ n := by
  obtain ⟨S, hS⟩ := poly_le_two_pow (2 * k)
  refine ⟨2 ^ (S + 2 * A + 2 * B + 8), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by have := Nat.two_pow_pos (S + 2 * A + 2 * B + 8); omega
  obtain ⟨_, hlo, hhi⟩ := bitLen_bounds_pos hn1
  have hb_gt : S + 2 * A + 2 * B + 8 < bitLen n := Classical.byContradiction fun hle => by
    have := two_pow_mono (show bitLen n ≤ S + 2 * A + 2 * B + 8 by omega); omega
  have hbase : A * bitLen n + B ≤ (bitLen n - 1) ^ 2 := by
    rw [Nat.pow_two]
    have h1 : A * bitLen n + B ≤ (A + B + 1) * bitLen n := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have ha : 2 * (A + B + 1) ≤ bitLen n - 1 := by omega
    have hb2 : bitLen n ≤ 2 * (bitLen n - 1) := by omega
    have h2 : (A + B + 1) * bitLen n ≤ (bitLen n - 1) * (bitLen n - 1) := by
      calc (A + B + 1) * bitLen n ≤ (A + B + 1) * (2 * (bitLen n - 1)) := Nat.mul_le_mul_left _ hb2
        _ = (2 * (A + B + 1)) * (bitLen n - 1) := by rw [← Nat.mul_assoc, Nat.mul_comm (A + B + 1) 2]
        _ ≤ (bitLen n - 1) * (bitLen n - 1) := Nat.mul_le_mul_right _ ha
    omega
  have hpk : (A * bitLen n + B) ^ k ≤ ((bitLen n - 1) ^ 2) ^ k := pow_mono_left hbase k
  rw [← Nat.pow_mul] at hpk
  exact Nat.le_trans hpk (Nat.le_trans (hS (bitLen n - 1) (by omega)) hlo)

private theorem zero_n_o1 : forall m : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (0 : Nat) ^ m ≤ n
  | 0 => ⟨1, fun _ hn => by simp [hn]⟩
  | m + 1 => ⟨1, fun _ _ => by simp⟩

private theorem combine_n_o1 {T1 T2 : Nat -> Nat}
    (h1 : forall m, exists N, forall n, N ≤ n -> T1 n ^ m ≤ n)
    (h2 : forall m, exists N, forall n, N ≤ n -> T2 n ^ m ≤ n)
    (A B C D : Nat) :
    forall k, exists N, forall n, N ≤ n -> (A * T1 n + B * T2 n + C * bitLen n + D) ^ k ≤ n := by
  intro k
  let K := A + B + C + D + 1
  have hK_def : K = A + B + C + D + 1 := rfl
  obtain ⟨N1, hN1⟩ := h1 (2 * k)
  obtain ⟨N2, hN2⟩ := h2 (2 * k)
  obtain ⟨Nb, hNb⟩ := bitLen_n_o1 1 1 (2 * k)
  refine ⟨max (max N1 N2) (max Nb (K ^ (2 * k))), fun n hn => ?_⟩
  let m := max (max (T1 n) (T2 n)) (bitLen n + 1)
  have hm_def : m = max (max (T1 n) (T2 n)) (bitLen n + 1) := rfl
  have hlin : A * T1 n + B * T2 n + C * bitLen n + D ≤ K * m := by
    have ht1 : T1 n ≤ m := by omega
    have ht2 : T2 n ≤ m := by omega
    have hbl : bitLen n + 1 ≤ m := by omega
    have p1 := Nat.mul_le_mul_left A ht1
    have p2 := Nat.mul_le_mul_left B ht2
    have p3 : C * bitLen n ≤ C * m := Nat.mul_le_mul_left C (by omega)
    have p4 : D ≤ D * m := by simpa [Nat.mul_one] using Nat.mul_le_mul_left D (show 1 ≤ m by omega)
    have hsum : A * m + B * m + C * m + D * m ≤ K * m := by
      rw [hK_def, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    omega
  by_cases hmK : m ≤ K
  · have hkm : K * m ≤ K ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left K hmK
    have hpk := pow_mono_left (Nat.le_trans hlin hkm) k
    rw [← Nat.pow_mul] at hpk; omega
  · have hkm : K * m ≤ m ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right m (by omega)
    have hpk := pow_mono_left (Nat.le_trans hlin hkm) k
    rw [← Nat.pow_mul] at hpk
    have hm_bound : m ^ (2 * k) ≤ n := by
      by_cases hc1 : m = T1 n; · rw [hc1]; exact hN1 n (by omega)
      · by_cases hc2 : m = T2 n; · rw [hc2]; exact hN2 n (by omega)
        · have hc3 : m = bitLen n + 1 := by omega
          rw [hc3]; simpa using hNb n (by omega)
    omega

private theorem shift_right_n_o1 {T : Nat -> Nat}
    (hT : forall m, exists N, forall n, N ≤ n -> T n ^ m ≤ n) :
    forall m, exists N, forall n, N ≤ n -> T (n + 1) ^ m ≤ n := by
  intro m; obtain ⟨N, hN⟩ := hT (m + 1)
  refine ⟨max N 1, fun n hn => ?_⟩
  have h := hN (n + 1) (by omega)
  by_cases ht2 : 2 ≤ T (n + 1)
  · have hmul : T (n + 1) ^ m * 2 ≤ T (n + 1) ^ (m + 1) := by
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ ht2
    omega
  · have ht1 : T (n + 1) ≤ 1 := by omega
    have hp1 : T (n + 1) ^ m ≤ 1 ^ m := pow_mono_left ht1 m
    simp at hp1; omega

private theorem shift_left_n_o1 {T : Nat -> Nat}
    (hT : forall m, exists N, forall n, N ≤ n -> T n ^ m ≤ n) :
    forall m, exists N, forall n, N ≤ n -> T (n - 1) ^ m ≤ n := by
  intro m; obtain ⟨N, hN⟩ := hT m
  refine ⟨N + 1, fun n hn => ?_⟩
  exact Nat.le_trans (hN (n - 1) (by omega)) (by omega)

private theorem hard_succ_iff (f : Nat -> Bool) :
    (HardLinear (fun n => f (n + 1)) ↔ HardLinear f) ∧
    (HardSublinear (fun n => f (n + 1)) ↔ HardSublinear f) ∧
    (HardRobust (fun n => f (n + 1)) ↔ HardRobust f) := by
  have h_match : forall g : Nat -> Bool, (fun n => match n with | 0 => g 0 | m + 1 => g (m + 1)) = g := by
    intro g; funext n; cases n <;> rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hsh ⟨M, C, hM⟩
    have hs := (computes_succ_and_pred_machines hM false).1
    refine hsh ⟨succMachine M, 2 * C + 4, hs.mono fun n => ?_⟩
    have hb := bitLen_le_self n
    have hc2 : C * (n + 1 + 1) ≤ 2 * C * (n + 1) := by
      calc C * (n + 1 + 1) ≤ C * (2 * (n + 1)) := Nat.mul_le_mul_left C (by omega)
        _ = 2 * C * (n + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm C 2]
    rw [Nat.add_mul]; omega
  · intro hf ⟨M, C, hM⟩
    have hp := (computes_succ_and_pred_machines hM (f 0)).2
    rw [h_match f] at hp
    refine hf ⟨predMachine M (f 0), C + 7, hp.mono fun n => ?_⟩
    have hb := bitLen_le_self n
    have hc1 : C * (n - 1 + 1) ≤ C * (n + 1) := Nat.mul_le_mul_left C (by omega)
    rw [Nat.add_mul]; omega
  · intro hsh ⟨M, T, hM, ho⟩
    have hs := (computes_succ_and_pred_machines hM false).1
    refine hsh ⟨succMachine M, _, hs, fun k => ?_⟩
    obtain ⟨N1, hN1⟩ := ho (4 * k)
    obtain ⟨N2, hN2⟩ := bitLen_littleO_linear (2 * k)
    refine ⟨max (max N1 N2) 2, fun n hn => ?_⟩
    have a1 := hN1 (n + 1) (by omega)
    have a2 := hN2 n (by omega)
    rw [Nat.mul_assoc 4 k] at a1
    rw [Nat.mul_assoc 2 k, Nat.mul_add, ← Nat.mul_assoc k 2] at a2
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc k 2]; omega
  · intro hf ⟨M, T, hM, ho⟩
    have hp := (computes_succ_and_pred_machines hM (f 0)).2
    rw [h_match f] at hp
    refine hf ⟨predMachine M (f 0), _, hp, fun k => ?_⟩
    obtain ⟨N1, hN1⟩ := ho (2 * k)
    obtain ⟨N2, hN2⟩ := bitLen_littleO_linear (2 * k)
    refine ⟨max (N1 + 1) N2, fun n hn => ?_⟩
    have a1 := hN1 (n - 1) (by omega)
    have a2 := hN2 n (by omega)
    rw [Nat.mul_assoc 2 k] at a1
    rw [Nat.mul_assoc 2 k, Nat.mul_add, ← Nat.mul_assoc k 2] at a2
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc k 2]; omega
  · intro hsh ⟨M, T, hM, hno⟩
    have hs := (computes_succ_and_pred_machines hM false).1
    refine hsh ⟨succMachine M, _, hs, fun k => ?_⟩
    obtain ⟨N, hN⟩ := combine_n_o1 (T2 := fun _ => 0) (shift_right_n_o1 hno) zero_n_o1 1 0 2 2 k
    refine ⟨N, fun n hn => ?_⟩
    simpa only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] using hN n hn
  · intro hf ⟨M, T, hM, hno⟩
    have hp := (computes_succ_and_pred_machines hM (f 0)).2
    rw [h_match f] at hp
    refine hf ⟨predMachine M (f 0), _, hp, fun k => ?_⟩
    obtain ⟨N, hN⟩ := combine_n_o1 (T2 := fun _ => 0) (shift_left_n_o1 hno) zero_n_o1 1 0 2 5 k
    refine ⟨N, fun n hn => ?_⟩
    simpa only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] using hN n hn

/-- **Shift, Complement, and Eventual-Equality Invariance Theorem (`hard_shift_and_eventually_eq_iff`):**
all three hardness levels (`HardLinear`, `HardSublinear`, `HardRobust`) are invariant (`iff`) under
arbitrary index shifts `fun n => f (n + k)`, bitwise negation `fun n => !f n`, and arbitrary finite
modifications (`exists K, forall n >= K, f n = g n`). -/
theorem hard_shift_and_eventually_eq_iff :
    (forall (f : Nat -> Bool) (k : Nat),
      (HardLinear (fun n => f (n + k)) ↔ HardLinear f) ∧
      (HardSublinear (fun n => f (n + k)) ↔ HardSublinear f) ∧
      (HardRobust (fun n => f (n + k)) ↔ HardRobust f)) ∧
    (forall f : Nat -> Bool,
      (HardLinear (fun n => !f n) ↔ HardLinear f) ∧
      (HardSublinear (fun n => !f n) ↔ HardSublinear f) ∧
      (HardRobust (fun n => !f n) ↔ HardRobust f)) ∧
    (forall (f g : Nat -> Bool), (exists K : Nat, forall n : Nat, K ≤ n -> f n = g n) ->
      (HardLinear f ↔ HardLinear g) ∧ (HardSublinear f ↔ HardSublinear g) ∧ (HardRobust f ↔ HardRobust g)) := by
  have hsh : forall (f : Nat -> Bool) (k : Nat),
      (HardLinear (fun n => f (n + k)) ↔ HardLinear f) ∧
      (HardSublinear (fun n => f (n + k)) ↔ HardSublinear f) ∧
      (HardRobust (fun n => f (n + k)) ↔ HardRobust f) := by
    intro f k; induction k generalizing f with
    | zero => simp
    | succ k ih =>
      have heq : (fun n => f (n + (k + 1))) = (fun n => (fun m => f (m + 1)) (n + k)) := by
        funext n; exact congrArg f (by omega)
      rw [heq]
      obtain ⟨i1, i2, i3⟩ := ih (fun m => f (m + 1))
      obtain ⟨s1, s2, s3⟩ := hard_succ_iff f
      exact ⟨i1.trans s1, i2.trans s2, i3.trans s3⟩
  have hnot_one : forall f : Nat -> Bool,
      (HardLinear f -> HardLinear (fun n => !f n)) ∧
      (HardSublinear f -> HardSublinear (fun n => !f n)) ∧
      (HardRobust f -> HardRobust (fun n => !f n)) := by
    intro f
    have hnn : (fun n => !(!f n)) = f := funext fun n => Bool.not_not (f n)
    refine ⟨fun hf ⟨M, C, hM⟩ => hf ⟨negateMachine M, C, by simpa [hnn] using computes_not hM⟩,
            fun hf ⟨M, T, hM, ho⟩ => hf ⟨negateMachine M, T, by simpa [hnn] using computes_not hM, ho⟩,
            fun hf ⟨M, T, hM, hno⟩ => hf ⟨negateMachine M, T, by simpa [hnn] using computes_not hM, hno⟩⟩
  refine ⟨hsh, fun f => ?_, fun f g ⟨K, hK⟩ => ?_⟩
  · have hnn : (fun n => !(!f n)) = f := funext fun n => Bool.not_not (f n)
    obtain ⟨a1, a2, a3⟩ := hnot_one f
    obtain ⟨b1, b2, b3⟩ := hnot_one (fun n => !f n)
    rw [hnn] at b1 b2 b3; exact ⟨⟨b1, a1⟩, ⟨b2, a2⟩, ⟨b3, a3⟩⟩
  · have hfg_K : (fun n => f (n + K)) = (fun n => g (n + K)) := funext fun n => hK (n + K) (by omega)
    obtain ⟨f1, f2, f3⟩ := hsh f K
    obtain ⟨g1, g2, g3⟩ := hsh g K
    rw [hfg_K] at f1 f2 f3
    exact ⟨f1.symm.trans g1, f2.symm.trans g2, f3.symm.trans g3⟩

/-- Parity of Problem 2's cumulative black count `blackCount n`, and XOR derivative of `center`. -/
def blackCountParity (n : Nat) : Bool := decide (blackCount n % 2 = 1)

def xorDerivCenter (n : Nat) : Bool := xor (center n) (center (n + 1))

private theorem center_eq_xor_blackCountParity (n : Nat) :
    center n = xor (blackCountParity n) (blackCountParity (n + 1)) := by
  have hstep : blackCount (n + 1) = blackCount n + (if center n then 1 else 0) := by
    unfold blackCount; rw [List.range_succ, List.filter_append, List.length_append]
    cases hcn : center n <;> simp [List.filter, hcn]
  unfold blackCountParity; rw [hstep]
  cases hcn : center n
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.xor_self]
  · simp only [↓reduceIte]
    by_cases hm : blackCount n % 2 = 1
    · rw [decide_eq_true hm, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hm, decide_eq_true (by omega)]; rfl

private theorem pair_xor_succ_hard {f : Nat -> Bool} :
    (HardLinear (fun n => xor (f n) (f (n + 1))) -> HardLinear f) ∧
    (HardSublinear (fun n => xor (f n) (f (n + 1))) -> HardSublinear f) ∧
    (HardRobust (fun n => xor (f n) (f (n + 1))) -> HardRobust f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hxh ⟨M, C, hM⟩
    have hs := (computes_succ_and_pred_machines hM false).1
    have hp := computes_pairOpMachine xor hM hs
    refine hxh ⟨pairOpMachine xor M (succMachine M), 8 * C + 10, hp.mono fun n => ?_⟩
    have hb := bitLen_le_self n
    have hc2 : C * (n + 1 + 1) ≤ 2 * (C * (n + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 C, Nat.mul_assoc]
      exact Nat.mul_le_mul_left C (by omega)
    have hc8 : 8 * C * (n + 1) = 8 * (C * (n + 1)) := Nat.mul_assoc 8 C (n + 1)
    rw [Nat.add_mul, hc8]; omega
  · intro hxh ⟨M, T, hM, ho⟩
    have hs := (computes_succ_and_pred_machines hM false).1
    have hp := computes_pairOpMachine xor hM hs
    refine hxh ⟨pairOpMachine xor M (succMachine M), _, hp, fun k => ?_⟩
    obtain ⟨N1, hN1⟩ := ho (18 * k)
    obtain ⟨N2, hN2⟩ := ho (8 * k)
    obtain ⟨N3, hN3⟩ := bitLen_littleO_linear (3 * k)
    refine ⟨max (max N1 N2) (max N3 4), fun n hn => ?_⟩
    have a1 := hN1 n (by omega)
    have a2 := hN2 (n + 1) (by omega)
    have a3 := hN3 n (by omega)
    rw [Nat.mul_assoc 18 k] at a1
    rw [Nat.mul_assoc 8 k] at a2
    rw [Nat.mul_assoc 3 k, Nat.mul_add, ← Nat.mul_assoc k 2, Nat.mul_comm k 2, Nat.mul_assoc 2 k, Nat.mul_comm k 6] at a3
    have g1 : k * (6 * T n) = 6 * (k * T n) := by rw [← Nat.mul_assoc, Nat.mul_comm k 6, Nat.mul_assoc]
    have g2 : k * (2 * bitLen n) = 2 * (k * bitLen n) := by rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, g1, g2, Nat.mul_comm k 2, Nat.mul_comm k 6]
    omega
  · intro hxh ⟨M, T, hM, hno⟩
    have hs := (computes_succ_and_pred_machines hM false).1
    have hp := computes_pairOpMachine xor hM hs
    refine hxh ⟨pairOpMachine xor M (succMachine M), _, hp, ?_⟩
    have hc := combine_n_o1 hno (shift_right_n_o1 hno) 6 1 2 8
    intro k; obtain ⟨N, hN⟩ := hc k
    refine ⟨N, fun n hn => ?_⟩
    have hle : 6 * T n + (T (n + 1) + 2 * bitLen n + 2) + 6 ≤ 6 * T n + 1 * T (n + 1) + 2 * bitLen n + 8 := by omega
    exact Nat.le_trans (pow_mono_left hle k) (hN n hn)

/-- **Problem 3 Reductions to `blackCount` Parity, `xorDerivCenter`, `cellW`, and `cell135` (`problem3_hierarchy_implies_blackCountParity_and_seed_equivalences`):**
1. `Problem3 -> HardLinear blackCountParity`, `Problem3Verbal -> HardSublinear blackCountParity`,
   and `Problem3Robust -> HardRobust blackCountParity`;
2. `HardLinear xorDerivCenter -> Problem3`, `HardSublinear xorDerivCenter -> Problem3Verbal`,
   and `HardRobust xorDerivCenter -> Problem3Robust`;
3. Exact two-way equivalence across all three hardness levels between `fun t => cell t (-1)`,
   `fun t => cellW t 0`, and `fun t => cell135 t 0`. -/
theorem problem3_hierarchy_implies_blackCountParity_and_seed_equivalences :
    ((Problem3 -> HardLinear blackCountParity) ∧
     (Problem3Verbal -> HardSublinear blackCountParity) ∧
     (Problem3Robust -> HardRobust blackCountParity)) ∧
    ((HardLinear xorDerivCenter -> Problem3) ∧
     (HardSublinear xorDerivCenter -> Problem3Verbal) ∧
     (HardRobust xorDerivCenter -> Problem3Robust)) ∧
    ((HardLinear (fun t => cellW t 0) ↔ HardLinear (fun t => cell t (-1))) ∧
     (HardLinear (fun t => cell135 t 0) ↔ HardLinear (fun t => cell t (-1))) ∧
     (HardSublinear (fun t => cellW t 0) ↔ HardSublinear (fun t => cell t (-1))) ∧
     (HardSublinear (fun t => cell135 t 0) ↔ HardSublinear (fun t => cell t (-1))) ∧
     (HardRobust (fun t => cellW t 0) ↔ HardRobust (fun t => cell t (-1))) ∧
     (HardRobust (fun t => cell135 t 0) ↔ HardRobust (fun t => cell t (-1)))) := by
  have hcen_eq : (fun n => xor (blackCountParity n) (blackCountParity (n + 1))) = center :=
    funext fun n => (center_eq_xor_blackCountParity n).symm
  obtain ⟨b1, b2, b3⟩ := pair_xor_succ_hard (f := blackCountParity)
  rw [hcen_eq] at b1 b2 b3
  obtain ⟨d1, d2, d3⟩ := pair_xor_succ_hard (f := center)
  obtain ⟨hsh, hnot, _⟩ := hard_shift_and_eventually_eq_iff
  have hW_sh : (fun t => cellW (t + 1) 0) = (fun t => cell t (-1)) := funext fun t => cellW_succ t 0
  have h135_not : (fun t => cell135 t 0) = (fun t => !cellW t 0) := funext fun t => cell135_eq_not_cellW t 0
  obtain ⟨w1, w2, w3⟩ := hsh (fun t => cellW t 0) 1
  rw [hW_sh] at w1 w2 w3
  obtain ⟨n1, n2, n3⟩ := hnot (fun t => cellW t 0)
  rw [← h135_not] at n1 n2 n3
  exact ⟨⟨b1, b2, b3⟩, ⟨d1, d2, d3⟩,
    ⟨w1.symm, n1.trans w1.symm, w2.symm, n2.trans w2.symm, w3.symm, n3.trans w3.symm⟩⟩

/-! ### 5. Unconditional Jen dyadic-shell time and space lower bounds on `(center, cellW)` & `(center, cell135)` -/

private theorem cw_time_ge {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat}
    (hM : Computes M f T) {k : Nat} (hnot : ¬ Rule30LeftReset.EvPer f (2 ^ k)) :
    exists r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧ k + 1 ≤ T r := by
  refine Classical.byContradiction fun h => ?_
  have hwin : forall r : Nat, 2 ^ (k - 1) ≤ r -> r < 2 ^ (k - 1) + 2 ^ k -> T r ≤ k := by
    intro r hr1 hr2; refine Classical.byContradiction fun hgt => h ⟨r, hr1, hr2, by omega⟩
  exact hnot ⟨2 ^ (k - 1), period_of_canon_window_time_le hM hwin⟩

private theorem cw_rightSpan_ge {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat}
    (hM : Computes M f T) {k : Nat} (hnot : ¬ Rule30LeftReset.EvPer f (2 ^ k)) :
    exists r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧ k + 1 ≤ RightSpan M r (T r) := by
  refine Classical.byContradiction fun h => ?_
  have hwin : forall r : Nat, 2 ^ (k - 1) ≤ r -> r < 2 ^ (k - 1) + 2 ^ k -> ScansBelow M r (T r) (k : Int) := by
    intro r hr1 hr2; rw [scansBelow_iff_rightSpan_le]
    refine Classical.byContradiction fun hgt => h ⟨r, hr1, hr2, by omega⟩
  exact hnot ⟨2 ^ (k - 1), (period_and_halt_of_canon_window_scansBelow hM hwin).1⟩

/-- **Unconditional Jen Dyadic-Shell Time & Space Lower Bounds (`unconditional_jen_dyadic_shell_time_and_space_bounds`):**
without assuming `Problem1` or `Problem3`, for **every** pair of machines `(M0, MW)` computing
`center` and `fun t => cellW t 0` (resp. `fun t => cell135 t 0`) in times `(T0, TW)` and **every** `k : Nat`,
there exists an input `r` in `[2^(k - 1), 2^(k - 1) + 2^k)` where at least one of the two machines
takes at least `k + 1` steps and scans right-span at least `k + 1`. -/
theorem unconditional_jen_dyadic_shell_time_and_space_bounds :
    (forall {M0 MW : Machine} {T0 TW : Nat -> Nat},
      Computes M0 center T0 -> Computes MW (fun t => cellW t 0) TW -> forall k : Nat,
        (exists r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧ (k + 1 ≤ T0 r ∨ k + 1 ≤ TW r)) ∧
        (exists r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧
          (k + 1 ≤ RightSpan M0 r (T0 r) ∨ k + 1 ≤ RightSpan MW r (TW r)))) ∧
    (forall {M0 M135 : Machine} {T0 T135 : Nat -> Nat},
      Computes M0 center T0 -> Computes M135 (fun t => cell135 t 0) T135 -> forall k : Nat,
        (exists r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧ (k + 1 ≤ T0 r ∨ k + 1 ≤ T135 r)) ∧
        (exists r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧
          (k + 1 ≤ RightSpan M0 r (T0 r) ∨ k + 1 ≤ RightSpan M135 r (T135 r)))) := by
  refine ⟨?_, ?_⟩
  · intro M0 MW T0 TW h0 hW k
    have hnot_both : ¬ Rule30LeftReset.EvPer center (2 ^ k) ∨ ¬ Rule30LeftReset.EvPer (fun t => cellW t 0) (2 ^ k) := by
      by_cases hc : Rule30LeftReset.EvPer center (2 ^ k)
      · right; rintro ⟨T_W, hperW⟩
        rcases hc with ⟨T_0, hper0⟩
        exact problem1_black_or_white ⟨⟨T_0, 2 ^ k, Nat.two_pow_pos k, hper0⟩,
          ⟨T_W, 2 ^ k, Nat.two_pow_pos k, hperW⟩⟩
      · exact Or.inl hc
    rcases hnot_both with hnc | hnW
    · obtain ⟨r1, hl1, hr1, ht1⟩ := cw_time_ge h0 hnc
      obtain ⟨r2, hl2, hr2, hs2⟩ := cw_rightSpan_ge h0 hnc
      exact ⟨⟨r1, hl1, hr1, Or.inl ht1⟩, ⟨r2, hl2, hr2, Or.inl hs2⟩⟩
    · obtain ⟨r1, hl1, hr1, ht1⟩ := cw_time_ge hW hnW
      obtain ⟨r2, hl2, hr2, hs2⟩ := cw_rightSpan_ge hW hnW
      exact ⟨⟨r1, hl1, hr1, Or.inr ht1⟩, ⟨r2, hl2, hr2, Or.inr hs2⟩⟩
  · intro M0 M135 T0 T135 h0 h135 k
    have hnot_both : ¬ Rule30LeftReset.EvPer center (2 ^ k) ∨ ¬ Rule30LeftReset.EvPer (fun t => cell135 t 0) (2 ^ k) := by
      by_cases hc : Rule30LeftReset.EvPer center (2 ^ k)
      · right; rintro ⟨T_1, hper1⟩
        rcases hc with ⟨T_0, hper0⟩
        exact problem1_30_or_135 ⟨⟨T_0, 2 ^ k, Nat.two_pow_pos k, hper0⟩,
          ⟨T_1, 2 ^ k, Nat.two_pow_pos k, hper1⟩⟩
      · exact Or.inl hc
    rcases hnot_both with hnc | hn1
    · obtain ⟨r1, hl1, hr1, ht1⟩ := cw_time_ge h0 hnc
      obtain ⟨r2, hl2, hr2, hs2⟩ := cw_rightSpan_ge h0 hnc
      exact ⟨⟨r1, hl1, hr1, Or.inl ht1⟩, ⟨r2, hl2, hr2, Or.inl hs2⟩⟩
    · obtain ⟨r1, hl1, hr1, ht1⟩ := cw_time_ge h135 hn1
      obtain ⟨r2, hl2, hr2, hs2⟩ := cw_rightSpan_ge h135 hn1
      exact ⟨⟨r1, hl1, hr1, Or.inr ht1⟩, ⟨r2, hl2, hr2, Or.inr hs2⟩⟩

end Ruliology.CellularAutomata.Rule30TuringReductions
