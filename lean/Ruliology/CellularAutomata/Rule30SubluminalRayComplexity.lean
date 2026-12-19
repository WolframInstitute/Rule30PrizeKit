module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30SubluminalBorders
public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30Problem3Bounds
public import Ruliology.CellularAutomata.Rule30TuringReductions
public import Ruliology.CellularAutomata.Rule30WhiteSeed

/-!
# Affine-stride compilers, hardness implications along rays of slope `p/q`, and machine bounds by slope in Rule 30

Formalizes one-pass binary affine arithmetic compilers on `Rule30Problem3.Machine`, one-way
hardness implications along rays of slope `p/q` with `|p| < q`, reduction of negative columns and
negative-offset rays to offsets `0` and `1`, dyadic-shell lower bounds for adjacent rays of slope
`p/q` with `|p| < q`, and explicit `O(1)` and `bitLen n + 1` machine bounds for rays of slope `p/q`
with `|p| >= q` over `Rule30SubluminalBorders`, `Rule30TuringReductions`, `Rule30Problem3Bounds`,
`Rule30Diagonals`, and `Rule30WhiteSeed`. Throughout, `Rule30SubluminalBorders.cellWorldline p q x0`
denotes the ray `t ↦ cell t (x0 + (p * t) / q)` of rational slope `p/q` and integer offset `x0`.

## Headlines

1. `affine_stride_hardness_iff`: constructs one-pass binary compilers `mulAddMachine`
   (`t ↦ a * t + r`), `divMachine` (`n ↦ n / a`), and `modEqMachine` (`n ↦ decide (n % a = r)`)
   to prove `Hard* f ↔ ∃ r < a, Hard* (fun k => f (a * k + r))` for `HardLinear`, `HardSublinear`,
   and `HardRobust` and every `a >= 1`, yielding the residue-class equivalences for `Problem3`,
   `Problem3Verbal`, and `Problem3Robust`.
2. `ray_hard_imp_east_neighbor`: for every ray of slope `p/q` with `q > 0` and `-q < p < q`,
   unrolls the leftward Rule 30 relation across one period `q` to a step where the ray position
   does not increase, proving the one-way implications from hardness at offset `x0` to offset
   `x0 + 1` or `x0 + 2`, to offset `x0 + 1` or the pointwise OR of offsets `x0 + 1` and `x0 + 2`
   when `0 <= p < q`, and to at least one of `{x0 + k, x0 + k + 1}` for every `k : Nat`.
3. `west_column_hard_imp_center_or_one`: proves one-way hardness implications from `cellW · 0`
   and from every negative column `cell · (-k)` (`k >= 1`) to `center` or `cell · 1`, and more
   generally from every ray of slope `p/q` (`-q < p < q`) at offset `-k` (`k >= 1`) to offset `0`
   or offset `1`.
4. `adjacent_rays_dyadic_lower_bound`: combines non-joint-periodicity of adjacent rays from
   `Rule30SubluminalBorders` with `Rule30Problem3Bounds` (`cw_time_ge`, `cw_rightSpan_ge`) to show
   that for any initial row with a leftmost black cell, any slope `p/q` with `-q < p < q`, and any
   machines computing offsets `x0` and `x0 + 1` (or offset `x0` and `(!r0_x0) && r0_x1` when
   `0 <= p < q`), at least one machine takes `>= k + 1` steps and has `RightSpan >= k + 1`
   somewhere in `[2^(k-1), 2^(k-1) + 2^k)` for every `k : Nat`.
5. `ray_machine_bounds_by_slope`: constructs `O(1)`-step machines for rays of slope `p/q` with
   `p < -q` or `q < p`, `((-x0).toNat + 1)`-step machines for slope `p = q`, and
   `(bitLen n + 1)`-step machines for `p = -q` or `p = q` (so no ray of slope `p/q` with `|p| >= q`
   is hard in any of the three senses), together with the dyadic-shell lower bound on adjacent
   rays of slope `p/q` with `-q < p < q`.

## Scope

The hardness transfers along rays of slope `p/q` with `-q < p < q` are one-way implications; no
ray of slope `p/q` with `|p| < q` is proved hard, and `Problem1` and `Problem3` for `center`
remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SubluminalRayComplexity
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Diagonals
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30SubluminalBorders
open Ruliology.CellularAutomata.Rule30Problem3
open Ruliology.CellularAutomata.Rule30Problem3Bounds
open Ruliology.CellularAutomata.Rule30TuringReductions
open Ruliology.CellularAutomata.Rule30WhiteSeed

/-! ### 1. Bit-Length Equivalence and Binary-Operation Hardness Closure -/

private theorem bitLen_eq_zero_iff (n : Nat) : Rule30Problem3Bounds.bitLen n = 0 ↔ n = 0 := by
  rw [Rule30Problem3Bounds.bitLen.eq_1]
  split <;> simp_all

private theorem bitLen_pos_eq_succ_div2 {n : Nat} (hn : 0 < n) :
    Rule30Problem3Bounds.bitLen n = Rule30Problem3Bounds.bitLen (n / 2) + 1 := by
  let L1 := Rule30Problem3Bounds.bitLen n
  let L2 := Rule30Problem3Bounds.bitLen (n / 2)
  have hL1_pos : 1 ≤ L1 := by
    apply Classical.byContradiction; intro h
    have := (bitLen_eq_zero_iff n).1 (by omega); omega
  have hn_lt : n < 2 ^ L1 := lt_two_pow_bitLen n
  have hd_lt : n / 2 < 2 ^ L2 := lt_two_pow_bitLen (n / 2)
  have h1 : ¬ (L2 + 1 < L1) := fun hlt => by
    have hle : 2 ^ (L2 + 1) ≤ n := two_pow_le_of_lt_bitLen (n := n) (t := L2 + 1) hlt
    rw [Nat.pow_succ] at hle; omega
  have h2 : ¬ (L1 < L2 + 1) := fun hlt => by
    have hle : 2 ^ (L1 - 1) ≤ n / 2 := two_pow_le_of_lt_bitLen (n := n / 2) (t := L1 - 1) (by omega)
    have hpow : 2 ^ ((L1 - 1) + 1) = 2 ^ (L1 - 1) * 2 := Nat.pow_succ 2 (L1 - 1)
    rw [show (L1 - 1) + 1 = L1 by omega] at hpow
    omega
  omega

private theorem tr_bitLen_eq (n : Nat) :
    Rule30TuringReductions.bitLen n = Rule30Problem3Bounds.bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold Rule30TuringReductions.bitLen
    by_cases hn : n = 0
    · subst hn; simp [Rule30Problem3Bounds.bitLen]
    · have hpos : 0 < n := by omega
      rw [ite_eq_right hn, ih (n / 2) (Nat.div_lt_self hpos (by decide)), bitLen_pos_eq_succ_div2 hpos]
      omega

private theorem mul_bitLen_le (A B k : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → k * (A * Rule30Problem3Bounds.bitLen n + B) ≤ n := by
  obtain ⟨N, hN⟩ := bitLen_n_o1 (k * A) (k * B) 1
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [tr_bitLen_eq, Nat.pow_one] at h1
  rw [Nat.mul_add, ← Nat.mul_assoc]; exact h1

private theorem not_hard_of_bitLen_bound {f : Nat → Bool} {M : Machine} {A B : Nat}
    (hM : Computes M f (fun n => A * Rule30Problem3Bounds.bitLen n + B)) :
    ¬ HardLinear f ∧ ¬ HardSublinear f ∧ ¬ HardRobust f := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact h ⟨M, A + B, hM.mono fun n => by
      have hbl : Rule30Problem3Bounds.bitLen n ≤ n := by rw [← tr_bitLen_eq]; exact bitLen_le_self n
      have h1 : A * Rule30Problem3Bounds.bitLen n ≤ A * (n + 1) := Nat.mul_le_mul_left A (by omega)
      have h2 : B ≤ B * (n + 1) := Nat.le_mul_of_pos_right B (Nat.succ_pos n)
      rw [Nat.add_mul]; omega⟩
  · intro h; exact h ⟨M, fun n => A * Rule30Problem3Bounds.bitLen n + B, hM, fun k => mul_bitLen_le A B k⟩
  · intro h; refine h ⟨M, fun n => A * Rule30Problem3Bounds.bitLen n + B, hM, fun k => ?_⟩
    obtain ⟨N, hN⟩ := bitLen_n_o1 A B k
    exact ⟨N, fun n hn => by dsimp only; rw [← tr_bitLen_eq]; exact hN n hn⟩

private theorem not_hard_of_const_bound {f : Nat → Bool} {M : Machine} {B : Nat}
    (hM : Computes M f (fun _ => B)) :
    ¬ HardLinear f ∧ ¬ HardSublinear f ∧ ¬ HardRobust f :=
  not_hard_of_bitLen_bound (A := 0) (B := B) (by simpa using hM)

private theorem hard_of_binary_op (op : Bool → Bool → Bool) (f₁ f₂ : Nat → Bool) :
    (HardLinear (fun n => op (f₁ n) (f₂ n)) → HardLinear f₁ ∨ HardLinear f₂) ∧
    (HardSublinear (fun n => op (f₁ n) (f₂ n)) → HardSublinear f₁ ∨ HardSublinear f₂) ∧
    (HardRobust (fun n => op (f₁ n) (f₂ n)) → HardRobust f₁ ∨ HardRobust f₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hhard; apply Classical.byContradiction; intro hnot
    obtain ⟨M₁, C₁, h₁⟩ := Classical.byContradiction fun h => hnot (Or.inl h)
    obtain ⟨M₂, C₂, h₂⟩ := Classical.byContradiction fun h => hnot (Or.inr h)
    exact hhard ⟨pairOpMachine op M₁ M₂, 6 * C₁ + C₂ + 6, (computes_pairOpMachine op h₁ h₂).mono fun n => by
      show 6 * (C₁ * (n + 1)) + C₂ * (n + 1) + 6 ≤ (6 * C₁ + C₂ + 6) * (n + 1)
      have h6 : 6 ≤ 6 * (n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have ha : 6 * (C₁ * (n + 1)) = (6 * C₁) * (n + 1) := (Nat.mul_assoc 6 C₁ (n + 1)).symm
      rw [Nat.add_mul, Nat.add_mul, ha]; omega⟩
  · intro hhard; apply Classical.byContradiction; intro hnot
    obtain ⟨M₁, T₁, h₁, ho₁⟩ := Classical.byContradiction fun h => hnot (Or.inl h)
    obtain ⟨M₂, T₂, h₂, ho₂⟩ := Classical.byContradiction fun h => hnot (Or.inr h)
    refine hhard ⟨pairOpMachine op M₁ M₂, fun n => 6 * T₁ n + T₂ n + 6, computes_pairOpMachine op h₁ h₂, fun k => ?_⟩
    obtain ⟨N₁, hN₁⟩ := ho₁ (36 * (k + 1))
    obtain ⟨N₂, hN₂⟩ := ho₂ (6 * (k + 1))
    refine ⟨max (max N₁ N₂) (36 * (k + 1)), fun n hn => ?_⟩
    have h1 := hN₁ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left _ _)) hn)
    have h2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left _ _)) hn)
    have h3 : 36 * (k + 1) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hk_le : k * (6 * T₁ n + T₂ n + 6) ≤ (2 * (k + 1)) * (6 * T₁ n + T₂ n + 6) :=
      Nat.mul_le_mul_right _ (by omega)
    have hm1 : (2 * (k + 1)) * (6 * T₁ n) = (12 * (k + 1)) * T₁ n := by rw [← Nat.mul_assoc]; congr 1; omega
    have h6 : (2 * (k + 1)) * 6 = 12 * (k + 1) := by omega
    have hexp : (2 * (k + 1)) * (6 * T₁ n + T₂ n + 6) = (12 * (k + 1)) * T₁ n + (2 * (k + 1)) * T₂ n + 12 * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_add, hm1, h6]
    have hs1 : 3 * ((12 * (k + 1)) * T₁ n) = (36 * (k + 1)) * T₁ n := by rw [← Nat.mul_assoc]; congr 1; omega
    have hs2 : 3 * ((2 * (k + 1)) * T₂ n) = (6 * (k + 1)) * T₂ n := by rw [← Nat.mul_assoc]; congr 1; omega
    dsimp only; rw [hexp] at hk_le; omega
  · intro hhard; apply Classical.byContradiction; intro hnot
    obtain ⟨M₁, T₁, h₁, ho₁⟩ := Classical.byContradiction fun h => hnot (Or.inl h)
    obtain ⟨M₂, T₂, h₂, ho₂⟩ := Classical.byContradiction fun h => hnot (Or.inr h)
    refine hhard ⟨pairOpMachine op M₁ M₂, fun n => 6 * T₁ n + T₂ n + 6, computes_pairOpMachine op h₁ h₂, fun k => ?_⟩
    obtain ⟨N₁, hN₁⟩ := ho₁ (k + 1)
    obtain ⟨N₂, hN₂⟩ := ho₂ (k + 1)
    refine ⟨max (max N₁ N₂) ((13 ^ k) ^ (k + 1) + 2), fun n hn => ?_⟩
    have h1 := hN₁ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left _ _)) hn)
    have h2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left _ _)) hn)
    have h3 : (13 ^ k) ^ (k + 1) + 2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    let m := max (max (T₁ n) (T₂ n)) 1
    have hbase : 6 * T₁ n + T₂ n + 6 ≤ 13 * m := by
      have hm1 : T₁ n ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hm2 : T₂ n ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hm3 : 1 ≤ m := Nat.le_max_right _ _
      omega
    have hmk : m ^ (k + 1) ≤ n := by
      rcases Nat.le_total (T₁ n) (T₂ n) with h12 | h21
      · rcases Nat.le_total (T₂ n) 1 with h20 | h2g
        · have hm : m = 1 := by dsimp only [m]; rw [Nat.max_eq_right h12, Nat.max_eq_right h20]
          rw [hm, Nat.one_pow]; omega
        · have hm : m = T₂ n := by dsimp only [m]; rw [Nat.max_eq_right h12, Nat.max_eq_left h2g]
          rw [hm]; exact h2
      · rcases Nat.le_total (T₁ n) 1 with h10 | h1g
        · have hm : m = 1 := by dsimp only [m]; rw [Nat.max_eq_left h21, Nat.max_eq_right h10]
          rw [hm, Nat.one_pow]; omega
        · have hm : m = T₁ n := by dsimp only [m]; rw [Nat.max_eq_left h21, Nat.max_eq_left h1g]
          rw [hm]; exact h1
    have hpow_k : (6 * T₁ n + T₂ n + 6) ^ k ≤ (13 * m) ^ k := pow_mono_left hbase k
    rw [Nat.mul_pow] at hpow_k
    have hm_pow : m ^ (k + 1) = m * m ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    dsimp only
    rcases Nat.le_total (13 ^ k) m with h13m | hm13
    · have hprod : 13 ^ k * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right _ h13m
      omega
    · have hprod : 13 ^ k * m ^ k ≤ 13 ^ k * (13 ^ k) ^ k := Nat.mul_le_mul_left _ (pow_mono_left hm13 k)
      have h13pow : (13 ^ k) ^ (k + 1) = 13 ^ k * (13 ^ k) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

private theorem cell_west_step (t : Nat) (x : Int) :
    cell t (x - 1) = xor (cell (t + 1) x) (cell t x || cell t (x + 1)) := by
  change cell t (x - 1) = xor (xor (cell t (x - 1)) (cell t x || cell t (x + 1))) (cell t x || cell t (x + 1))
  cases cell t (x - 1) <;> cases (cell t x || cell t (x + 1)) <;> rfl

/-! ### 2. One-Pass Affine-Stride Compilers and Residue-Class Hardness Equivalences -/

abbrev mulCarryMax (a r : Nat) : Nat := a + r + 1

/-- In-place one-pass LSB-to-MSB binary affine preprocessor `t |-> a * t + r` (`a >= 1`).
Uses state `0` as initial carry `r`, states `1 .. mulCarryMax a r + 1` as carry `p.val - 1`,
state `mulCarryMax a r + 2` as rewind, and states `>= mulCarryMax a r + 3` for `M`.
Halts with `f (a * t + r)` in `T (a * t + r) + 2 * bitLen (a * t + r) + 2` steps. -/
abbrev mulAddMachine (a r : Nat) (M : Machine) : Machine where
  q := mulCarryMax a r + 3 + M.q
  s := M.s
  δ := fun p sym =>
    if hcarry : p.val ≤ mulCarryMax a r + 1 then
      let c := if p.val = 0 then r else p.val - 1
      if sym.val = 1 ∨ sym.val = 2 then
        let b := if sym.val = 2 then 1 else 0
        let v := a * b + c
        let c' := min (v / 2) (mulCarryMax a r)
        let outSym : Fin (M.s + 3) := if v % 2 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
        .inr (⟨c' + 1, by omega⟩, outSym, .right)
      else if sym.val = 0 then
        if c = 0 then
          .inr (⟨mulCarryMax a r + 2, by omega⟩, ⟨0, by omega⟩, .left)
        else
          let c' := min (c / 2) (mulCarryMax a r)
          let outSym : Fin (M.s + 3) := if c % 2 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
          .inr (⟨c' + 1, by omega⟩, outSym, .right)
      else
        .inl false
    else if hrew : p.val = mulCarryMax a r + 2 then
      if sym.val = 0 then
        .inr (⟨mulCarryMax a r + 3, by omega⟩, ⟨0, by omega⟩, .right)
      else
        .inr (⟨mulCarryMax a r + 2, by omega⟩, sym, .left)
    else
      let mp : Fin (M.q + 1) := ⟨min (p.val - (mulCarryMax a r + 3)) M.q, by omega⟩
      match M.δ mp sym with
      | .inl b => .inl b
      | .inr (p', a', d) => .inr (⟨mulCarryMax a r + 3 + p'.val, by omega⟩, a', d)

private theorem mulAdd_rewind_run (a r : Nat) (M : Machine) :
    ∀ (k : Nat) (tp : Int → Fin (M.s + 3)),
      (∀ i : Int, 0 ≤ i → i < (k : Int) → (tp i).val = 1 ∨ (tp i).val = 2) →
      (tp (-1)).val = 0 →
      runFrom (M := mulAddMachine a r M) ⟨⟨mulCarryMax a r + 2, by dsimp only [mulAddMachine]; omega⟩, (k : Int) - 1, tp⟩ (k + 1) =
      .inr ⟨⟨mulCarryMax a r + 3, by dsimp only [mulAddMachine]; omega⟩, 0, tp⟩ := by
  intro k; induction k with
  | zero =>
    intro tp _ hneg
    dsimp only [runFrom, Cfg.step, mulAddMachine]
    have hnotc : ¬ (mulCarryMax a r + 2 ≤ mulCarryMax a r + 1) := by omega
    rw [dite_eq_right hnotc, dite_eq_left rfl, show ((0 : Nat) : Int) - 1 = -1 by omega, ite_eq_left hneg]
    dsimp only [Move.apply]
    congr 1; congr 1; funext i; by_cases hi : i = -1
    · rw [ite_eq_left hi, hi]; exact Fin.ext hneg.symm
    · rw [ite_eq_right hi]
  | succ k ih =>
    intro tp hpos hneg
    have hstep1 : runFrom (M := mulAddMachine a r M) ⟨⟨mulCarryMax a r + 2, by dsimp only [mulAddMachine]; omega⟩, ((k + 1 : Nat) : Int) - 1, tp⟩ 1 =
        .inr ⟨⟨mulCarryMax a r + 2, by dsimp only [mulAddMachine]; omega⟩, (k : Int) - 1, tp⟩ := by
      dsimp only [runFrom, Cfg.step, mulAddMachine]
      have hnotc : ¬ (mulCarryMax a r + 2 ≤ mulCarryMax a r + 1) := by omega
      have hidx : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      have hne0 : (tp (k : Int)).val ≠ 0 := by rcases hpos (k : Int) (by omega) (by omega) with h | h <;> omega
      rw [dite_eq_right hnotc, dite_eq_left rfl, hidx, ite_eq_right hne0]
      dsimp only [Move.apply]
      congr 1; congr 1; funext i; split <;> simp_all
    have hchain := runFrom_chain (t2 := k + 1) hstep1
    rw [show 1 + (k + 1) = k + 2 by omega] at hchain
    rw [hchain]
    exact ih tp (fun i hi1 hi2 => hpos i hi1 (by omega)) hneg

private abbrev applyDelta {M : Machine} (c : Cfg M)
    (res : Bool ⊕ (Fin (M.q + 1) × Fin (M.s + 3) × Move)) : Bool ⊕ Cfg M :=
  match res with
  | .inl b => .inl b
  | .inr (p, a, d) => .inr ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩

private theorem step_of_delta {M : Machine} (c : Cfg M)
    {res : Bool ⊕ (Fin (M.q + 1) × Fin (M.s + 3) × Move)}
    (h : M.δ c.state (c.tape c.head) = res) :
    runFrom c 1 = applyDelta c res := by
  dsimp only [runFrom, Cfg.step, applyDelta]; rw [h]; rfl

private theorem testBit_to_div_mod_aux (n : Nat) : ∀ j : Nat, n.testBit j = decide ((n / 2 ^ j) % 2 = 1)
  | 0 => by simp
  | j + 1 => by
    have ih := testBit_to_div_mod_aux (n / 2) j
    have hdiv : n / 2 / 2 ^ j = n / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ j), ← Nat.pow_succ]
    rw [hdiv] at ih; rw [Nat.testBit_add_one]; exact ih

private theorem testBit_to_div_mod {n j : Nat} : n.testBit j = decide ((n / 2 ^ j) % 2 = 1) :=
  testBit_to_div_mod_aux n j

private theorem init_tape_nat (M : Machine) (m j : Nat) :
    (M.init m).tape (j : Int) =
      if 2 ^ j ≤ m then (if m.testBit j then ⟨2, by omega⟩ else ⟨1, by omega⟩) else ⟨0, by omega⟩ := by
  dsimp only [Machine.init]
  have h0 : (0 : Int) ≤ (j : Int) := by omega
  have hto : ((j : Int)).toNat = j := by omega
  by_cases hp : 2 ^ j ≤ m
  · have hp' : (0 : Int) ≤ (j : Int) ∧ 2 ^ ((j : Int)).toNat ≤ m := ⟨h0, by rwa [hto]⟩
    rw [ite_eq_left hp', ite_eq_left hp]
    have htb : m.testBit ((j : Int)).toNat = m.testBit j := congrArg m.testBit hto
    cases hbj : m.testBit j
    · rw [ite_eq_right (by rw [htb, hbj]; decide), ite_eq_right Bool.false_ne_true]
    · rw [ite_eq_left (by rw [htb, hbj]), ite_eq_left rfl]
  · have hp' : ¬ ((0 : Int) ≤ (j : Int) ∧ 2 ^ ((j : Int)).toNat ≤ m) := fun h => hp (by rw [← hto]; exact h.2)
    rw [ite_eq_right hp', ite_eq_right hp]

private theorem ite_cond_congr {α : Type} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (x y : α) : (if P then x else y) = (if Q then x else y) := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

private theorem mulAdd_carry_sim (a r : Nat) (ha : 1 ≤ a) (M : Machine) :
    ∀ (len k q : Nat) (st : Fin ((mulAddMachine a r M).q + 1)) (tp : Int → Fin (M.s + 3)),
      st.val ≤ mulCarryMax a r + 1 →
      (if st.val = 0 then r else st.val - 1) ≤ mulCarryMax a r →
      (∀ i : Int, (k : Int) ≤ i → tp i = if 0 ≤ i ∧ 2 ^ (i.toNat - k) ≤ q then (if q.testBit (i.toNat - k) then ⟨2, by omega⟩ else ⟨1, by omega⟩) else ⟨0, by omega⟩) →
      Rule30Problem3Bounds.bitLen (a * q + (if st.val = 0 then r else st.val - 1)) = len →
      runFrom (M := mulAddMachine a r M) ⟨st, (k : Int), tp⟩ (len + 1) =
      .inr ⟨⟨mulCarryMax a r + 2, by dsimp only [mulAddMachine]; omega⟩, ((k + len : Nat) : Int) - 1,
        fun i => if i < (k : Int) then tp i else (M.init (a * q + (if st.val = 0 then r else st.val - 1))).tape (i - (k : Int))⟩ := by
  intro len; induction len with
  | zero =>
    intro k q st tp hst _hc htp hlen
    generalize hc_def : (if st.val = 0 then r else st.val - 1) = c at hlen ⊢
    have htot0 : a * q + c = 0 := (bitLen_eq_zero_iff _).1 hlen
    have hc0 : c = 0 := by omega
    have hc0' : (if st.val = 0 then r else st.val - 1) = 0 := by rw [hc_def]; exact hc0
    have hq0 : q = 0 := by
      apply Classical.byContradiction; intro hne
      have : 1 ≤ a * q := Nat.mul_pos (by omega) (by omega); omega
    have htpk : tp (k : Int) = ⟨0, by omega⟩ := by
      rw [htp (k : Int) (by omega), ite_eq_right (fun h => by have := h.2; have := Nat.two_pow_pos (Int.toNat (k : Int) - k); omega)]
    have hδ : (mulAddMachine a r M).δ st (tp (k : Int)) =
        .inr (⟨mulCarryMax a r + 2, by dsimp only [mulAddMachine]; omega⟩, ⟨0, by omega⟩, .left) := by
      rw [htpk]; dsimp only [mulAddMachine]
      rw [dite_eq_left hst, ite_eq_right (by omega : ¬ (0 = 1 ∨ 0 = 2)), ite_eq_left rfl, ite_eq_left hc0']
    change runFrom (M := mulAddMachine a r M) ⟨st, (k : Int), tp⟩ 1 = _
    rw [step_of_delta _ hδ]; dsimp only [applyDelta, Move.apply]
    refine cfg_inr_eq rfl (by dsimp only; omega) (funext fun i => ?_); dsimp only
    by_cases hi : i < (k : Int)
    · rw [ite_eq_right (by omega : i ≠ (k : Int)), ite_eq_left hi]
    · rw [ite_eq_right hi]
      have hd : i - (k : Int) = (((i - (k : Int)).toNat : Nat) : Int) := by omega
      have h2p2 := Nat.two_pow_pos (i - (k : Int)).toNat
      by_cases heq : i = (k : Int)
      · rw [ite_eq_left heq, htot0, hd, init_tape_nat M 0 (i - (k : Int)).toNat, ite_eq_right (by omega)]
      · rw [ite_eq_right heq, htp i (by omega), htot0, hq0, hd, init_tape_nat M 0 (i - (k : Int)).toNat]
        have h2p1 := Nat.two_pow_pos (i.toNat - k)
        rw [ite_eq_right (fun h => by have := h.2; omega), ite_eq_right (by omega)]
  | succ m ih =>
    intro k q st tp hst hc htp hlen
    generalize hc_def : (if st.val = 0 then r else st.val - 1) = c at hc hlen ⊢
    have htot_pos : 0 < a * q + c := by
      apply Classical.byContradiction; intro h0
      have := (bitLen_eq_zero_iff _).2 (by omega : a * q + c = 0); omega
    let b : Nat := if q % 2 = 1 then 1 else 0
    let v : Nat := a * b + c
    let q' : Nat := q / 2
    let c' : Nat := v / 2
    have hq_decomp : q = 2 * q' + b := by dsimp only [b, q']; split <;> omega
    have htot_eq : a * q + c = 2 * (a * q') + v := by
      dsimp only [v]; rw [hq_decomp, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]; omega
    have htot_div : (a * q + c) / 2 = a * q' + c' := by dsimp only [c']; omega
    have htot_mod : (a * q + c) % 2 = v % 2 := by omega
    have hc'_le : c' ≤ mulCarryMax a r := by
      have hab : a * b ≤ a := by dsimp only [b]; split <;> simp
      dsimp only [c', v, mulCarryMax] at hc ⊢; omega
    have hlen' : Rule30Problem3Bounds.bitLen (a * q' + c') = m := by
      have hbl := bitLen_pos_eq_succ_div2 htot_pos
      rw [htot_div] at hbl; omega
    let st' : Fin ((mulAddMachine a r M).q + 1) := ⟨c' + 1, by dsimp only [mulAddMachine]; omega⟩
    have hst'_c : (if st'.val = 0 then r else st'.val - 1) = c' := by dsimp only [st']; simp
    let outSym : Fin (M.s + 3) := if v % 2 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    let tp' : Int → Fin (M.s + 3) := fun i => if i = (k : Int) then outSym else tp i
    have hδ : (mulAddMachine a r M).δ st (tp (k : Int)) = .inr (st', outSym, .right) := by
      by_cases hq0 : q = 0
      · have htpk : tp (k : Int) = ⟨0, by omega⟩ := by
          rw [htp (k : Int) (by omega), ite_eq_right (fun h => by have := h.2; have := Nat.two_pow_pos (Int.toNat (k : Int) - k); omega)]
        have hc_ne0' : (if st.val = 0 then r else st.val - 1) ≠ 0 := by
          rw [hc_def]; rw [hq0, Nat.mul_zero, Nat.zero_add] at htot_pos; omega
        have hv_eq : v = c := by simp [v, b, hq0]
        rw [htpk]; dsimp only [mulAddMachine]
        rw [dite_eq_left hst, ite_eq_right (by omega : ¬ (0 = 1 ∨ 0 = 2)), ite_eq_left rfl, ite_eq_right hc_ne0']
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only [st', c']; rw [hc_def, ← hv_eq, Nat.min_eq_left hc'_le]
        · apply Prod.ext
          · dsimp only [outSym]; apply ite_cond_congr; rw [hc_def, hv_eq]
          · rfl
      · have hq1 : 1 ≤ q := by omega
        have hto_k : ((k : Int)).toNat - k = 0 := by omega
        have htpk_cond : (0 : Int) ≤ (k : Int) ∧ 2 ^ (((k : Int)).toNat - k) ≤ q := ⟨by omega, by rw [hto_k, Nat.pow_zero]; exact hq1⟩
        by_cases hodd : q % 2 = 1
        · have htb : q.testBit (((k : Int)).toNat - k) = true := by
            rw [hto_k, testBit_to_div_mod, Nat.pow_zero, Nat.div_one, decide_eq_true hodd]
          have htpk : tp (k : Int) = ⟨2, by omega⟩ := by rw [htp (k : Int) (by omega), ite_eq_left htpk_cond, ite_eq_left htb]
          have hb1 : b = 1 := by simp [b, hodd]
          rw [htpk]; dsimp only [mulAddMachine]
          rw [dite_eq_left hst, ite_eq_left (by omega : 2 = 1 ∨ 2 = 2)]
          congr 1; apply Prod.ext
          · apply Fin.ext; dsimp only [st', c', v]
            rw [hc_def, hb1, ite_eq_left rfl, Nat.min_eq_left (by dsimp only [c', v] at hc'_le; rw [hb1] at hc'_le; exact hc'_le)]
          · apply Prod.ext
            · dsimp only [outSym, v]; apply ite_cond_congr; rw [hc_def, hb1, ite_eq_left rfl]
            · rfl
        · have htb : q.testBit (((k : Int)).toNat - k) = false := by
            rw [hto_k, testBit_to_div_mod, Nat.pow_zero, Nat.div_one, decide_eq_false hodd]
          have htpk : tp (k : Int) = ⟨1, by omega⟩ := by
            rw [htp (k : Int) (by omega), ite_eq_left htpk_cond, ite_eq_right (by rw [htb]; decide)]
          have hb0 : b = 0 := by simp [b, hodd]
          rw [htpk]; dsimp only [mulAddMachine]
          rw [dite_eq_left hst, ite_eq_left (by omega : 1 = 1 ∨ 1 = 2)]
          congr 1; apply Prod.ext
          · apply Fin.ext; dsimp only [st', c', v]
            rw [hc_def, hb0, ite_eq_right (by omega : 1 ≠ 2), Nat.min_eq_left (by dsimp only [c', v] at hc'_le; rw [hb0] at hc'_le; exact hc'_le)]
          · apply Prod.ext
            · dsimp only [outSym, v]; apply ite_cond_congr; rw [hc_def, hb0, ite_eq_right (by omega : 1 ≠ 2)]
            · rfl
    have hstep1 : runFrom (M := mulAddMachine a r M) ⟨st, (k : Int), tp⟩ 1 = .inr ⟨st', ((k + 1 : Nat) : Int), tp'⟩ := by
      rw [step_of_delta _ hδ]; dsimp only [applyDelta, Move.apply]; exact cfg_inr_eq rfl (by dsimp only; omega) rfl
    have htp' : ∀ i : Int, ((k + 1 : Nat) : Int) ≤ i → tp' i = if 0 ≤ i ∧ 2 ^ (i.toNat - (k + 1)) ≤ q' then (if q'.testBit (i.toNat - (k + 1)) then ⟨2, by omega⟩ else ⟨1, by omega⟩) else ⟨0, by omega⟩ := by
      intro i hi; dsimp only [tp']; rw [ite_eq_right (by omega), htp i (by omega)]
      have hi0 : 0 ≤ i := by omega
      have hsub : i.toNat - k = (i.toNat - (k + 1)) + 1 := by omega
      have hle_iff : 2 ^ (i.toNat - k) ≤ q ↔ 2 ^ (i.toNat - (k + 1)) ≤ q' := by rw [hsub, Nat.pow_succ]; dsimp only [q']; omega
      have hbit_eq : q.testBit (i.toNat - k) = q'.testBit (i.toNat - (k + 1)) := by
        rw [hsub]; dsimp only [q']; rw [testBit_to_div_mod, testBit_to_div_mod, Nat.pow_succ, Nat.mul_comm (2 ^ (i.toNat - (k + 1))) 2, ← Nat.div_div_eq_div_mul]
      by_cases hp : 2 ^ (i.toNat - (k + 1)) ≤ q'
      · have hc1 : 0 ≤ i ∧ 2 ^ (i.toNat - k) ≤ q := ⟨hi0, hle_iff.mpr hp⟩
        have hc2 : 0 ≤ i ∧ 2 ^ (i.toNat - (k + 1)) ≤ q' := ⟨hi0, hp⟩
        rw [ite_eq_left hc1, ite_eq_left hc2, hbit_eq]
      · have hnc1 : ¬ (0 ≤ i ∧ 2 ^ (i.toNat - k) ≤ q) := fun h => hp (hle_iff.mp h.2)
        have hnc2 : ¬ (0 ≤ i ∧ 2 ^ (i.toNat - (k + 1)) ≤ q') := fun h => hp h.2
        rw [ite_eq_right hnc1, ite_eq_right hnc2]
    have hih := ih (k + 1) q' st' tp' (by dsimp only [st']; omega) (by rw [hst'_c]; exact hc'_le) htp' (by rw [hst'_c]; exact hlen')
    have hchain := runFrom_chain (t2 := m + 1) hstep1; rw [show 1 + (m + 1) = m + 1 + 1 by omega] at hchain
    rw [hchain, hih, hst'_c]
    refine cfg_inr_eq rfl (by dsimp only; omega) (funext fun i => ?_); dsimp only
    by_cases hi : i < (k : Int)
    · rw [ite_eq_left (by omega : i < ((k + 1 : Nat) : Int)), ite_eq_left hi]; dsimp only [tp']; rw [ite_eq_right (by omega)]
    · by_cases heq : i = (k : Int)
      · rw [heq, ite_eq_left (by omega : (k : Int) < ((k + 1 : Nat) : Int)), ite_eq_right (by omega)]
        dsimp only [tp', outSym]; rw [ite_eq_left rfl]
        have hz : (k : Int) - (k : Int) = ((0 : Nat) : Int) := by omega
        rw [hz, init_tape_nat M (a * q + c) 0, Nat.pow_zero, ite_eq_left (by omega : 1 ≤ a * q + c)]
        by_cases hv : v % 2 = 1
        · have htb : (a * q + c).testBit 0 = true := by rw [testBit_to_div_mod, Nat.pow_zero, Nat.div_one, htot_mod, decide_eq_true hv]
          rw [ite_eq_left hv, ite_eq_left htb]
        · have htb : (a * q + c).testBit 0 = false := by rw [testBit_to_div_mod, Nat.pow_zero, Nat.div_one, htot_mod, decide_eq_false hv]
          rw [ite_eq_right hv, ite_eq_right (by rw [htb]; decide)]
      · rw [ite_eq_right (by omega : ¬ i < ((k + 1 : Nat) : Int)), ite_eq_right hi]
        let d : Nat := (i - ((k + 1 : Nat) : Int)).toNat
        have hi1 : i - ((k + 1 : Nat) : Int) = (d : Int) := by omega
        have hi0 : i - (k : Int) = ((d + 1 : Nat) : Int) := by omega
        rw [hi1, hi0, init_tape_nat M (a * q' + c') d, init_tape_nat M (a * q + c) (d + 1)]
        have hle_iff : 2 ^ (d + 1) ≤ a * q + c ↔ 2 ^ d ≤ a * q' + c' := by rw [Nat.pow_succ, ← htot_div]; omega
        have hbit_eq : (a * q + c).testBit (d + 1) = (a * q' + c').testBit d := by
          rw [← htot_div, testBit_to_div_mod, testBit_to_div_mod, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, ← Nat.div_div_eq_div_mul]
        by_cases hp : 2 ^ d ≤ a * q' + c'
        · have hc2 : 2 ^ (d + 1) ≤ a * q + c := hle_iff.mpr hp
          rw [ite_eq_left hp, ite_eq_left hc2, hbit_eq]
        · have hnc2 : ¬ (2 ^ (d + 1) ≤ a * q + c) := fun h => hp (hle_iff.mp h)
          rw [ite_eq_right hp, ite_eq_right hnc2]

theorem computes_mulAddMachine (a r : Nat) (ha : 1 ≤ a) {M : Machine} {f : Nat → Bool} {T : Nat → Nat}
    (hM : Computes M f T) :
    Computes (mulAddMachine a r M) (fun t => f (a * t + r))
      (fun t => T (a * t + r) + 2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2) := by
  intro t; let L := Rule30Problem3Bounds.bitLen (a * t + r)
  change (mulAddMachine a r M).run t (T (a * t + r) + 2 * L + 2) = .inl (f (a * t + r))
  rw [run_eq_runFrom]
  have hst0 : (if (⟨0, Nat.succ_pos _⟩ : Fin ((mulAddMachine a r M).q + 1)).val = 0 then r else 0 - 1) = r := rfl
  have hcarry := mulAdd_carry_sim a r ha M L 0 t ⟨0, Nat.succ_pos _⟩ (M.init t).tape
    (Nat.zero_le _) (by rw [hst0]; dsimp only [mulCarryMax]; omega)
    (fun i hi => by dsimp only [Machine.init]; simp only [Nat.sub_zero, show 0 ≤ i by omega, true_and]) rfl
  rw [hst0, Nat.zero_add] at hcarry
  have htp_eq : (fun i : Int => if i < ((0 : Nat) : Int) then (M.init t).tape i else (M.init (a * t + r)).tape (i - ((0 : Nat) : Int))) = (M.init (a * t + r)).tape := by
    funext i; by_cases hi : i < ((0 : Nat) : Int)
    · rw [ite_eq_left hi]; dsimp only [Machine.init]
      rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.1; omega)]
    · rw [ite_eq_right hi, show i - ((0 : Nat) : Int) = i by omega]
  rw [htp_eq] at hcarry
  have hpos_bits : ∀ i : Int, 0 ≤ i → i < (L : Int) → ((M.init (a * t + r)).tape i).val = 1 ∨ ((M.init (a * t + r)).tape i).val = 2 := fun i hi1 hi2 => by
    have hi_eq : i = ((i.toNat : Nat) : Int) := by omega
    have hlt := two_pow_le_of_lt_bitLen (n := a * t + r) (t := i.toNat) (by omega)
    rw [hi_eq, init_tape_nat M (a * t + r) i.toNat, ite_eq_left hlt]
    cases (a * t + r).testBit i.toNat
    · rw [ite_eq_right Bool.false_ne_true]; exact Or.inl rfl
    · rw [ite_eq_left rfl]; exact Or.inr rfl
  have hrew := mulAdd_rewind_run a r M L (M.init (a * t + r)).tape hpos_bits (by simp [Machine.init])
  have hemb := runFrom_embed (M := M) (M' := mulAddMachine a r M)
    (fun p => ⟨mulCarryMax a r + 3 + p.val, by dsimp only [mulAddMachine]; have := p.isLt; omega⟩) (fun sym => sym)
    (fun p sym => by
      dsimp only [mulAddMachine]
      rw [dite_eq_right (by omega : ¬ (mulCarryMax a r + 3 + p.val ≤ mulCarryMax a r + 1)),
          dite_eq_right (by omega : ¬ (mulCarryMax a r + 3 + p.val = mulCarryMax a r + 2))]
      have hmp : (⟨min (mulCarryMax a r + 3 + p.val - (mulCarryMax a r + 3)) M.q, by omega⟩ : Fin (M.q + 1)) = p := by
        apply Fin.ext; dsimp only; have := p.isLt; omega
      generalize hres : M.δ p sym = res
      rcases res with b | ⟨p', a', d⟩ <;> rw [hmp, hres])
    (T (a * t + r)) (M.init (a * t + r))
  have hrun_M : runFrom (M.init (a * t + r)) (T (a * t + r)) = .inl (f (a * t + r)) := by rw [← run_eq_runFrom]; exact hM (a * t + r)
  rw [hrun_M] at hemb
  have htot : T (a * t + r) + 2 * L + 2 = (L + 1) + ((L + 1) + T (a * t + r)) := by omega
  have hinit_eq : (mulAddMachine a r M).init t = ⟨⟨0, Nat.succ_pos _⟩, (0 : Nat), (M.init t).tape⟩ := rfl
  rw [hinit_eq, htot, runFrom_chain hcarry, runFrom_chain hrew]
  exact hemb

private theorem hard_of_residue_hard (f : Nat → Bool) (a r : Nat) (ha : 1 ≤ a) :
    (HardLinear (fun t => f (a * t + r)) → HardLinear f) ∧
    (HardSublinear (fun t => f (a * t + r)) → HardSublinear f) ∧
    (HardRobust (fun t => f (a * t + r)) → HardRobust f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h ⟨M, C, hM⟩
    exact h ⟨mulAddMachine a r M, C * (a + r) + 2 * (a + r) + 2, (computes_mulAddMachine a r ha hM).mono fun t => by
      have hbl := (show Rule30Problem3Bounds.bitLen (a * t + r) ≤ (a * t + r) by rw [← tr_bitLen_eq]; exact bitLen_le_self (a * t + r))
      have hlin : a * t + r + 1 ≤ (a + r) * (t + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]; omega
      have hm1 := Nat.mul_le_mul_left C hlin
      have hm2 := Nat.mul_le_mul_left 2 (Nat.le_trans hbl (by omega : a * t + r ≤ (a + r) * (t + 1)))
      have hm3 : 2 ≤ 2 * (t + 1) := by omega
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega⟩
  · intro h ⟨M, T, hM, ho⟩
    refine h ⟨mulAddMachine a r M, fun t => T (a * t + r) + 2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2, computes_mulAddMachine a r ha hM, fun k => ?_⟩
    obtain ⟨N₁, hN₁⟩ := ho (2 * (k + 1) * (a + r + 1))
    obtain ⟨N₂, hN₂⟩ := mul_bitLen_le 2 2 (2 * (k + 1) * (a + r + 1))
    refine ⟨max (max N₁ N₂) 2, fun t ht => ?_⟩
    have ht2 : 2 ≤ t := Nat.le_trans (Nat.le_max_right _ _) ht
    have h1 := hN₁ (a * t + r) (by have := Nat.le_trans (Nat.le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left _ _)) ht; have := Nat.mul_le_mul_right t ha; omega)
    have h2 := hN₂ (a * t + r) (by have := Nat.le_trans (Nat.le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left _ _)) ht; have := Nat.mul_le_mul_right t ha; omega)
    have hlin : a * t + r ≤ (a + r + 1) * t := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_left r (by omega : 1 ≤ t); omega
    have hk1 : k * T (a * t + r) ≤ (k + 1) * T (a * t + r) := Nat.mul_le_mul_right _ (by omega)
    have hk2 : k * (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2) ≤ (k + 1) * (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2) := Nat.mul_le_mul_right _ (by omega)
    have hd1 : 2 * ((k + 1) * T (a * t + r)) = (2 * (k + 1)) * T (a * t + r) := (Nat.mul_assoc 2 (k + 1) _).symm
    have hs1 : (2 * (k + 1) * (a + r + 1)) * T (a * t + r) = (a + r + 1) * ((2 * (k + 1)) * T (a * t + r)) := by rw [← Nat.mul_assoc, Nat.mul_comm (2 * (k + 1)) (a + r + 1), Nat.mul_assoc]
    have hs2 : (2 * (k + 1) * (a + r + 1)) * (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2) = (a + r + 1) * ((2 * (k + 1)) * (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm (2 * (k + 1)) (a + r + 1), Nat.mul_assoc]
    have hpos : 0 < a + r + 1 := by omega
    have _ := hpos
    have hle1 : (2 * (k + 1)) * T (a * t + r) ≤ t := Nat.le_of_mul_le_mul_left (by rw [← hs1]; exact Nat.le_trans h1 hlin) hpos
    have hle2 : (2 * (k + 1)) * (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2) ≤ t := Nat.le_of_mul_le_mul_left (by rw [← hs2]; exact Nat.le_trans h2 hlin) hpos
    dsimp only; rw [Nat.add_assoc, Nat.mul_add]; have h21 : 2 * ((k + 1) * T (a * t + r)) = (2 * (k + 1)) * T (a * t + r) := (Nat.mul_assoc 2 (k + 1) _).symm; have h22 : 2 * ((k + 1) * (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2)) = (2 * (k + 1)) * (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2) := (Nat.mul_assoc 2 (k + 1) _).symm; omega
  · intro h ⟨M, T, hM, ho⟩
    refine h ⟨mulAddMachine a r M, fun t => T (a * t + r) + 2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2, computes_mulAddMachine a r ha hM, fun k => ?_⟩
    obtain ⟨N₁, hN₁⟩ := ho (2 * k + 2)
    obtain ⟨N₂, hN₂⟩ := (by simpa only [tr_bitLen_eq] using bitLen_n_o1 2 2 (2 * k + 2))
    refine ⟨max (max N₁ N₂) (max (2 ^ (k * (k + 1))) (a + r + 2)), fun t ht => ?_⟩
    have hN1_le : N₁ ≤ a * t + r := by have := Nat.le_trans (Nat.le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left _ _)) ht; have := Nat.mul_le_mul_right t ha; omega
    have hN2_le : N₂ ≤ a * t + r := by have := Nat.le_trans (Nat.le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left _ _)) ht; have := Nat.mul_le_mul_right t ha; omega
    have ht_ar : a + r + 2 ≤ t := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) ht
    have hlin : a * t + r ≤ t * t := by
      have h1 : a * t + r ≤ (a + r + 1) * t := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_left r (by omega : 1 ≤ t); omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_right t (by omega))
    let m := max (T (a * t + r)) (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2)
    have hsum : T (a * t + r) + (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2) ≤ 2 * m := by
      have := Nat.le_max_left (T (a * t + r)) (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2)
      have := Nat.le_max_right (T (a * t + r)) (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2); omega
    have hm_pow : m ^ (2 * k + 2) ≤ t * t := by
      rcases Nat.le_total (T (a * t + r)) (2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2) with hle | hge
      · have : m = 2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2 := Nat.max_eq_right hle
        rw [this]; exact Nat.le_trans (hN₂ _ hN2_le) hlin
      · have : m = T (a * t + r) := Nat.max_eq_left hge
        rw [this]; exact Nat.le_trans (hN₁ _ hN1_le) hlin
    have hsq : (m ^ (k + 1)) ^ 2 = m ^ (2 * k + 2) := by rw [← Nat.pow_mul]; congr 1; omega
    have hm_k1 : m ^ (k + 1) ≤ t := by
      apply Classical.byContradiction; intro hgt
      have hlt : t + 1 ≤ m ^ (k + 1) := by omega
      have := Nat.mul_le_mul hlt hlt
      rw [show m ^ (k + 1) * m ^ (k + 1) = (m ^ (k + 1)) ^ 2 by rw [Nat.pow_two], hsq] at this; exact Nat.not_le_of_gt (by rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega) (Nat.le_trans this hm_pow)
    have h2m : (2 * m) ^ k ≤ m ^ (k + 1) ∨ (2 * m) ^ k ≤ (2 ^ k) ^ (k + 1) := by
      rw [Nat.mul_pow]
      rcases Nat.le_total (2 ^ k) m with h2 | hm2
      · left; rw [Nat.pow_succ, Nat.mul_comm (m ^ k) m]; exact Nat.mul_le_mul_right _ h2
      · right; rw [Nat.pow_succ, Nat.mul_comm ((2 ^ k) ^ k) (2 ^ k)]; exact Nat.mul_le_mul_left _ (pow_mono_left hm2 k)
    dsimp only
    have hpow := pow_mono_left (show T (a * t + r) + 2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2 ≤ 2 * m by omega) k
    rcases h2m with hl | hr
    · exact Nat.le_trans hpow (Nat.le_trans hl hm_k1)
    · have h2t : 2 ^ (k * (k + 1)) ≤ t := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) ht
      exact Nat.le_trans hpow (Nat.le_trans hr (by
        rw [← Nat.pow_mul]; exact h2t))

private theorem div_two_pow_decomp (n j : Nat) : n / 2 ^ j = 2 * (n / 2 ^ (j + 1)) + (if n.testBit j then 1 else 0) := by
  have hdiv : n / 2 ^ (j + 1) = (n / 2 ^ j) / 2 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hdiv, testBit_to_div_mod]
  have hmod : (n / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hdm := Nat.div_add_mod (n / 2 ^ j) 2
  by_cases h1 : (n / 2 ^ j) % 2 = 1
  · rw [decide_eq_true h1, ite_eq_left rfl]; omega
  · rw [decide_eq_false h1, ite_eq_right Bool.false_ne_true]; omega

abbrev divDenom (a : Nat) : Nat := max a 1

private theorem div_step_arith (d H bit : Nat) (hd : 1 ≤ d) (hbit : bit ≤ 1) :
    let val := 2 * (H % d) + bit
    (if d ≤ val then val - d else val) < d ∧
    (2 * H + bit) / d = 2 * (H / d) + (if d ≤ val then 1 else 0) ∧
    (2 * H + bit) % d = (if d ≤ val then val - d else val) := by
  have hrem : H % d < d := Nat.mod_lt H (by omega)
  have hdm := Nat.div_add_mod H d
  rw [Nat.mul_comm d (H / d)] at hdm
  dsimp only; by_cases hle : d ≤ 2 * (H % d) + bit
  · rw [ite_eq_left hle, ite_eq_left hle]; have hr' : 2 * (H % d) + bit - d < d := by omega
    have heq : 2 * H + bit = (2 * (H / d) + 1) * d + (2 * (H % d) + bit - d) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    obtain ⟨h1, h2⟩ := Rule30Problem3Bounds.mul_add_div_mod (N := d) (r := 2 * (H / d) + 1) (u := 2 * (H % d) + bit - d) hr'; rw [heq]; exact ⟨hr', h1, h2⟩
  · rw [ite_eq_right hle, ite_eq_right hle]; have hr' : 2 * (H % d) + bit < d := by omega
    have heq : 2 * H + bit = (2 * (H / d)) * d + (2 * (H % d) + bit) := by rw [Nat.mul_assoc]; omega
    obtain ⟨h1, h2⟩ := Rule30Problem3Bounds.mul_add_div_mod (N := d) (r := 2 * (H / d)) (u := 2 * (H % d) + bit) hr'; rw [heq]; exact ⟨hr', h1, h2⟩

abbrev divStepRem (d rem bit : Nat) : Nat :=
  min (if d ≤ 2 * rem + bit then 2 * rem + bit - d else 2 * rem + bit) (d - 1)

abbrev divStepStFromRem (d rem : Nat) (seen : Bool) (bit : Nat) : Nat :=
  let qbit := decide (d ≤ 2 * rem + bit)
  1 + 2 * divStepRem d rem bit + (if (seen || qbit) then 1 else 0)

abbrev divStepSymFromRem (s d rem : Nat) (seen : Bool) (bit : Nat) : Fin (s + 3) :=
  if decide (d ≤ 2 * rem + bit) then ⟨2, by omega⟩
  else if seen then ⟨1, by omega⟩ else ⟨0, by omega⟩

abbrev divStepSt (d idx bit : Nat) : Nat :=
  divStepStFromRem d (min (idx / 2) (d - 1)) (decide (idx % 2 = 1)) bit

abbrev divStepSym (s d idx bit : Nat) : Fin (s + 3) :=
  divStepSymFromRem s d (min (idx / 2) (d - 1)) (decide (idx % 2 = 1)) bit

private theorem divStepSt_le (d idx bit : Nat) (hd : 1 ≤ d) :
    divStepSt d idx bit ≤ 2 * d := by
  dsimp only [divStepSt, divStepStFromRem]
  have hr : divStepRem d (min (idx / 2) (d - 1)) bit ≤ d - 1 := Nat.min_le_right _ _
  have hs : (if (decide (idx % 2 = 1) || decide (d ≤ 2 * min (idx / 2) (d - 1) + bit)) then 1 else 0) ≤ 1 := by
    cases (decide (idx % 2 = 1) || decide (d ≤ 2 * min (idx / 2) (d - 1) + bit)) <;> decide
  omega

private theorem divStep_spec (d H bit : Nat) (hd : 1 ≤ d) (hbit : bit ≤ 1) :
    let stIdx := 1 + 2 * (H % d) + (if 0 < H / d then 1 else 0)
    divStepSt d (stIdx - 1) bit =
      1 + 2 * ((2 * H + bit) % d) + (if 0 < (2 * H + bit) / d then 1 else 0) ∧
    ∀ s : Nat, divStepSym s d (stIdx - 1) bit =
      divStepSymFromRem s d (H % d) (decide (0 < H / d)) bit := by
  dsimp only
  let stIdx := 1 + 2 * (H % d) + (if 0 < H / d then 1 else 0)
  have hrem_lt : H % d < d := Nat.mod_lt H (by omega)
  have h1 : (stIdx - 1) / 2 = H % d := by dsimp only [stIdx]; split <;> omega
  have h2 : min ((stIdx - 1) / 2) (d - 1) = H % d := by rw [h1]; omega
  have hseen : decide ((stIdx - 1) % 2 = 1) = decide (0 < H / d) := by
    by_cases hp : 0 < H / d
    · have hm : (stIdx - 1) % 2 = 1 := by dsimp only [stIdx]; rw [ite_eq_left hp]; omega
      rw [decide_eq_true hm, decide_eq_true hp]
    · have hm : (stIdx - 1) % 2 ≠ 1 := by dsimp only [stIdx]; rw [ite_eq_right hp]; omega
      rw [decide_eq_false hm, decide_eq_false hp]
  refine ⟨?_, fun s => ?_⟩
  · change divStepStFromRem d (min ((stIdx - 1) / 2) (d - 1)) (decide ((stIdx - 1) % 2 = 1)) bit = _
    rw [h2, hseen]; dsimp only [divStepStFromRem, divStepRem]
    obtain ⟨hr', hdiv_eq, hmod_eq⟩ := div_step_arith d H bit hd hbit
    have hmin : min (if d ≤ 2 * (H % d) + bit then 2 * (H % d) + bit - d else 2 * (H % d) + bit) (d - 1) = (2 * H + bit) % d := by
      rw [Nat.min_eq_left (by omega), hmod_eq]
    rw [hmin, hdiv_eq]
    by_cases hpos : 0 < H / d <;> by_cases hle : d ≤ 2 * (H % d) + bit
    · rw [decide_eq_true hpos, decide_eq_true hle, ite_eq_left hle, ite_eq_left (by omega : 0 < 2 * (H / d) + 1)]; rfl
    · rw [decide_eq_true hpos, decide_eq_false hle, ite_eq_right hle, ite_eq_left (by omega : 0 < 2 * (H / d) + 0)]; rfl
    · rw [decide_eq_false hpos, decide_eq_true hle, ite_eq_left hle, ite_eq_left (by omega : 0 < 2 * (H / d) + 1)]; rfl
    · rw [decide_eq_false hpos, decide_eq_false hle, ite_eq_right hle, ite_eq_right (by omega : ¬ 0 < 2 * (H / d) + 0)]; rfl
  · change divStepSymFromRem s d (min ((stIdx - 1) / 2) (d - 1)) (decide ((stIdx - 1) % 2 = 1)) bit = _
    rw [h2, hseen]

abbrev divMachine (a : Nat) (M : Machine) : Machine where
  q := 2 * divDenom a + 1 + M.q
  s := M.s
  δ := fun p sym =>
    let d := divDenom a
    if p.val = 0 then
      if sym.val = 1 ∨ sym.val = 2 then .inr (⟨0, by omega⟩, sym, .right)
      else if sym.val = 0 then .inr (⟨1, by dsimp only [divDenom]; omega⟩, ⟨0, by omega⟩, .left)
      else .inl false
    else if p.val ≤ 2 * d then
      if sym.val = 1 ∨ sym.val = 2 then
        let bit := if sym.val = 2 then 1 else 0
        .inr (⟨divStepSt d (p.val - 1) bit, by have := divStepSt_le d (p.val - 1) bit (by dsimp only [d, divDenom]; omega); omega⟩,
              divStepSym M.s d (p.val - 1) bit, .left)
      else if sym.val = 0 then .inr (⟨2 * d + 1, by dsimp only [d]; omega⟩, ⟨0, by omega⟩, .right)
      else .inl false
    else
      let mp : Fin (M.q + 1) := ⟨min (p.val - (2 * d + 1)) M.q, by omega⟩
      match M.δ mp sym with
      | .inl b => .inl b
      | .inr (p', a', dir) => .inr (⟨2 * d + 1 + p'.val, by dsimp only [d]; have := p'.isLt; omega⟩, a', dir)

abbrev modEqMachine (a r : Nat) : Machine where
  q := 2 * divDenom a
  s := 0
  δ := fun p sym =>
    let d := divDenom a
    if p.val = 0 then
      if sym.val = 1 ∨ sym.val = 2 then .inr (⟨0, by omega⟩, sym, .right)
      else if sym.val = 0 then .inr (⟨1, by dsimp only [divDenom]; omega⟩, ⟨0, by omega⟩, .left)
      else .inl false
    else
      if sym.val = 1 ∨ sym.val = 2 then
        let bit := if sym.val = 2 then 1 else 0
        .inr (⟨divStepSt d (p.val - 1) bit, by have := divStepSt_le d (p.val - 1) bit (by dsimp only [d, divDenom]; omega); omega⟩,
              sym, .left)
      else if sym.val = 0 then .inl (decide (min ((p.val - 1) / 2) (d - 1) = r))
      else .inl false

private theorem div_scan_right (a : Nat) (M : Machine) (tp : Int → Fin (M.s + 3)) (L : Nat)
    (hdig : ∀ j : Nat, j < L → (tp (j : Int)).val = 1 ∨ (tp (j : Int)).val = 2) (hblk : tp (L : Int) = ⟨0, by omega⟩) :
    ∀ m : Nat, m ≤ L → runFrom (M := divMachine a M) ⟨⟨0, Nat.succ_pos _⟩, ((L - m : Nat) : Int), tp⟩ (m + 1) =
      .inr ⟨⟨1, by dsimp only [divMachine, divDenom]; omega⟩, (L : Int) - 1, tp⟩ := by
  intro m; induction m with
  | zero =>
    intro _; rw [Nat.sub_zero]
    have hδ : (divMachine a M).δ ⟨0, Nat.succ_pos _⟩ (tp (L : Int)) =
        .inr (⟨1, by dsimp only [divMachine, divDenom]; omega⟩, ⟨0, by omega⟩, .left) := by
      rw [hblk]; dsimp only [divMachine]
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ (0 = 1 ∨ 0 = 2)), ite_eq_left rfl]
    rw [step_of_delta _ hδ]; dsimp only [applyDelta, Move.apply]
    refine cfg_inr_eq rfl rfl (funext fun i => ?_); dsimp only
    by_cases hi : i = (L : Int)
    · rw [ite_eq_left hi, hi, hblk]
    · rw [ite_eq_right hi]
  | succ m ih =>
    intro hm; let j := L - (m + 1); have hjL : j < L := by omega
    have hδ : (divMachine a M).δ ⟨0, Nat.succ_pos _⟩ (tp (j : Int)) = .inr (⟨0, Nat.succ_pos _⟩, tp (j : Int), .right) := by
      dsimp only [divMachine]; rw [ite_eq_left rfl, ite_eq_left (hdig j hjL)]
    have hstep1 : runFrom (M := divMachine a M) ⟨⟨0, Nat.succ_pos _⟩, (j : Int), tp⟩ 1 = .inr ⟨⟨0, Nat.succ_pos _⟩, ((L - m : Nat) : Int), tp⟩ := by
      rw [step_of_delta _ hδ]; dsimp only [applyDelta, Move.apply]
      refine cfg_inr_eq rfl (by dsimp only; omega) (funext fun i => ?_); dsimp only
      by_cases hi : i = (j : Int)
      · rw [ite_eq_left hi, hi]
      · rw [ite_eq_right hi]
    have hchain := runFrom_chain (t2 := m + 1) hstep1; rw [show 1 + (m + 1) = m + 1 + 1 by omega] at hchain
    dsimp only [j] at hchain; rw [hchain]; exact ih (by omega)

private theorem div_walk_left (a : Nat) (M : Machine) (n : Nat) :
    let d := divDenom a
    ∀ (j : Nat) (tp : Int → Fin (M.s + 3)), j ≤ Rule30Problem3Bounds.bitLen n →
      (∀ i : Int, i < (j : Int) → tp i = (M.init n).tape i) → (∀ i : Int, (j : Int) ≤ i → tp i = (M.init (n / d)).tape i) →
      let H := n / 2 ^ j; let stIdx := 1 + 2 * (H % d) + (if 0 < H / d then 1 else 0)
      runFrom (M := divMachine a M) ⟨⟨stIdx, by dsimp only [stIdx, divMachine]; have := Nat.mod_lt H (show 0 < d by dsimp only [d, divDenom]; omega); split <;> omega⟩, (j : Int) - 1, tp⟩ (j + 1) =
      .inr ⟨⟨2 * d + 1, by dsimp only [divMachine, d]; omega⟩, 0, (M.init (n / d)).tape⟩ := by
  dsimp only; intro j; induction j with
  | zero =>
    intro tp _ hlt hge
    have hrem_lt : (n / 2 ^ 0) % divDenom a < divDenom a := Nat.mod_lt _ (by dsimp only [divDenom]; omega)
    let st0 : Fin ((divMachine a M).q + 1) :=
      ⟨1 + 2 * ((n / 2 ^ 0) % divDenom a) + (if 0 < (n / 2 ^ 0) / divDenom a then 1 else 0),
       by dsimp only [divMachine]; split <;> omega⟩
    have htp_m1 : tp (((0 : Nat) : Int) - 1) = ⟨0, by omega⟩ := by rw [hlt _ (by omega)]; simp [Machine.init]
    have hδ : (divMachine a M).δ st0 (tp (((0 : Nat) : Int) - 1)) =
        .inr (⟨2 * divDenom a + 1, by dsimp only [divMachine]; omega⟩, ⟨0, by omega⟩, .right) := by
      rw [htp_m1]; dsimp only [divMachine]
      have hst_ne0 : st0.val ≠ 0 := by dsimp only [st0]; split <;> omega
      have hst_le : st0.val ≤ 2 * divDenom a := by dsimp only [st0]; split <;> omega
      rw [ite_eq_right hst_ne0, ite_eq_left hst_le, ite_eq_right (by omega : ¬ (0 = 1 ∨ 0 = 2)), ite_eq_left rfl]
    change runFrom (M := divMachine a M) ⟨st0, ((0 : Nat) : Int) - 1, tp⟩ 1 = _
    rw [step_of_delta _ hδ]; dsimp only [applyDelta, Move.apply]
    refine cfg_inr_eq rfl (by dsimp only; omega) (funext fun i => ?_); dsimp only
    by_cases hi : i = ((0 : Nat) : Int) - 1
    · rw [ite_eq_left hi, hi]; simp [Machine.init]
    · rw [ite_eq_right hi]; by_cases hneg : i < 0
      · rw [hlt i (by omega)]; simp [Machine.init, show ¬ (0 ≤ i) by omega]
      · exact hge i (by omega)
  | succ j ih =>
    intro tp hjL hlt hge; let d := divDenom a; have hd1 : 1 ≤ d := by dsimp only [d, divDenom]; omega
    let H := n / 2 ^ (j + 1); have hrem_lt : H % d < d := Nat.mod_lt H (by omega)
    have h2j_le : 2 ^ j ≤ n := two_pow_le_of_lt_bitLen (by omega)
    let bit : Nat := if n.testBit j then 1 else 0; have hbit_le : bit ≤ 1 := by dsimp only [bit]; split <;> omega
    have hHj : n / 2 ^ j = 2 * H + bit := div_two_pow_decomp n j
    obtain ⟨_, hdiv_eq, _⟩ := div_step_arith d H bit hd1 hbit_le
    obtain ⟨hst_spec, hsym_spec⟩ := divStep_spec d H bit hd1 hbit_le
    let val := 2 * (H % d) + bit; let qbit := decide (d ≤ val); let seen := decide (0 < H / d)
    let outSym : Fin (M.s + 3) := if qbit then ⟨2, by omega⟩ else if seen then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let tp' : Int → Fin (M.s + 3) := fun i => if i = (j : Int) then outSym else tp i
    let stIdx := 1 + 2 * (H % d) + (if 0 < H / d then 1 else 0)
    let stIdx' := 1 + 2 * ((n / 2 ^ j) % d) + (if 0 < (n / 2 ^ j) / d then 1 else 0)
    let stCur : Fin ((divMachine a M).q + 1) := ⟨stIdx, by dsimp only [stIdx, divMachine]; split <;> omega⟩
    let stNxt : Fin ((divMachine a M).q + 1) := ⟨stIdx', by dsimp only [stIdx', divMachine]; have := Nat.mod_lt (n / 2 ^ j) (by omega : 0 < d); split <;> omega⟩
    let hd_j : Int := ((j + 1 : Nat) : Int) - 1
    have hhd_eq : hd_j = (j : Int) := by omega
    have htpj : tp hd_j = if n.testBit j then ⟨2, by omega⟩ else ⟨1, by omega⟩ := by
      rw [hhd_eq, hlt (j : Int) (by omega), init_tape_nat M n j, ite_eq_left h2j_le]
    have hδ : (divMachine a M).δ stCur (tp hd_j) = .inr (stNxt, outSym, .left) := by
      cases htb : n.testBit j
      · have hbit0 : (if (1 : Nat) = 2 then 1 else 0) = bit := by simp [bit, htb]
        have htpj0 : tp hd_j = ⟨1, by omega⟩ := by rw [htpj, htb, ite_eq_right Bool.false_ne_true]
        rw [htpj0]; dsimp only [divMachine, stCur]
        rw [ite_eq_right (by dsimp only [stIdx]; split <;> omega), ite_eq_left (by dsimp only [stIdx]; split <;> omega), ite_eq_left (by omega : 1 = 1 ∨ 1 = 2)]
        congr 1; apply Prod.ext
        · apply Fin.ext; change divStepSt d (stIdx - 1) (if (1 : Nat) = 2 then 1 else 0) = stIdx'
          rw [hbit0, hst_spec, ← hHj]
        · apply Prod.ext
          · change divStepSym M.s d (stIdx - 1) (if (1 : Nat) = 2 then 1 else 0) = outSym
            rw [hbit0]; exact hsym_spec M.s
          · rfl
      · have hbit1 : (if (2 : Nat) = 2 then 1 else 0) = bit := by simp [bit, htb]
        have htpj1 : tp hd_j = ⟨2, by omega⟩ := by rw [htpj, htb, ite_eq_left rfl]
        rw [htpj1]; dsimp only [divMachine, stCur]
        rw [ite_eq_right (by dsimp only [stIdx]; split <;> omega), ite_eq_left (by dsimp only [stIdx]; split <;> omega), ite_eq_left (by omega : 2 = 1 ∨ 2 = 2)]
        congr 1; apply Prod.ext
        · apply Fin.ext; change divStepSt d (stIdx - 1) (if (2 : Nat) = 2 then 1 else 0) = stIdx'
          rw [hbit1, hst_spec, ← hHj]
        · apply Prod.ext
          · change divStepSym M.s d (stIdx - 1) (if (2 : Nat) = 2 then 1 else 0) = outSym
            rw [hbit1]; exact hsym_spec M.s
          · rfl
    have hstep1 : runFrom (M := divMachine a M) ⟨stCur, hd_j, tp⟩ 1 = .inr ⟨stNxt, (j : Int) - 1, tp'⟩ := by
      rw [step_of_delta _ hδ]; dsimp only [applyDelta, Move.apply]
      refine cfg_inr_eq rfl (by dsimp only; omega) (funext fun i => ?_); dsimp only
      dsimp only [tp']; by_cases hi : i = (j : Int)
      · rw [ite_eq_left (by omega : i = hd_j), ite_eq_left hi]
      · rw [ite_eq_right (by omega : i ≠ hd_j), ite_eq_right hi]
    have hout_eq : outSym = (M.init (n / d)).tape (j : Int) := by
      have hnd_div : (n / d) / 2 ^ j = 2 * (H / d) + (if d ≤ val then 1 else 0) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm d (2 ^ j), ← Nat.div_div_eq_div_mul, hHj, hdiv_eq]
      have hpow_iff : 2 ^ j ≤ n / d ↔ (0 < H / d ∨ d ≤ val) := by
        have hpos2 : 0 < 2 ^ j := Nat.two_pow_pos j; constructor
        · intro hle; have := Nat.div_pos hle hpos2; rw [hnd_div] at this; by_cases h : d ≤ val <;> simp_all <;> omega
        · intro hor; have h1 : 1 ≤ (n / d) / 2 ^ j := by rw [hnd_div]; rcases hor with h | h <;> split <;> omega
          have := Nat.mul_le_mul_left (2 ^ j) h1; have := Nat.mul_div_le (n / d) (2 ^ j); omega
      have htb_nd : (n / d).testBit j = qbit := by
        rw [testBit_to_div_mod, hnd_div]; dsimp only [qbit]
        by_cases h : d ≤ val
        · rw [ite_eq_left h, decide_eq_true h, decide_eq_true (by omega : (2 * (H / d) + 1) % 2 = 1)]
        · rw [ite_eq_right h, decide_eq_false h, decide_eq_false (by omega : (2 * (H / d) + 0) % 2 ≠ 1)]
      rw [init_tape_nat M (n / d) j]; dsimp only [outSym]
      by_cases h1 : d ≤ val
      · have hq : qbit = true := decide_eq_true h1
        rw [ite_eq_left hq, ite_eq_left (hpow_iff.mpr (Or.inr h1)), ite_eq_left (htb_nd.trans hq)]
      · have hq : qbit = false := decide_eq_false h1
        rw [ite_eq_right (by rw [hq]; decide)]
        by_cases h2 : 0 < H / d
        · have hs : seen = true := decide_eq_true h2
          rw [ite_eq_left hs, ite_eq_left (hpow_iff.mpr (Or.inl h2)), ite_eq_right (by rw [htb_nd, hq]; decide)]
        · have hs : seen = false := decide_eq_false h2
          rw [ite_eq_right (by rw [hs]; decide), ite_eq_right (fun h => (hpow_iff.mp h).elim h2 h1)]
    have hlt' : ∀ i : Int, i < (j : Int) → tp' i = (M.init n).tape i := fun i hi => by dsimp only [tp']; rw [ite_eq_right (by omega)]; exact hlt i (by omega)
    have hge' : ∀ i : Int, (j : Int) ≤ i → tp' i = (M.init (n / d)).tape i := fun i hi => by
      dsimp only [tp']; by_cases heq : i = (j : Int)
      · rw [heq, ite_eq_left rfl, hout_eq]
      · rw [ite_eq_right heq]; exact hge i (by omega)
    have hchain := runFrom_chain (t2 := j + 1) hstep1; rw [show 1 + (j + 1) = j + 1 + 1 by omega] at hchain; rw [hchain]; exact ih tp' (by omega) hlt' hge'

theorem computes_divMachine (a : Nat) (ha : 1 ≤ a) {M : Machine} {g : Nat → Bool} {T : Nat → Nat} (hM : Computes M g T) :
    Computes (divMachine a M) (fun n => g (n / a)) (fun n => T (n / a) + 2 * Rule30Problem3Bounds.bitLen n + 2) := by
  intro n; have hd_eq : divDenom a = a := Nat.max_eq_left ha; let L := Rule30Problem3Bounds.bitLen n
  change (divMachine a M).run n (T (n / a) + 2 * L + 2) = .inl (g (n / a)); rw [run_eq_runFrom]
  have hdig : ∀ j : Nat, j < L → (((M.init n).tape (j : Int)).val = 1 ∨ ((M.init n).tape (j : Int)).val = 2) := fun j hj => by
    rw [init_tape_nat M n j, ite_eq_left (two_pow_le_of_lt_bitLen hj)]
    cases n.testBit j
    · rw [ite_eq_right Bool.false_ne_true]; exact Or.inl rfl
    · rw [ite_eq_left rfl]; exact Or.inr rfl
  have hblk : (M.init n).tape (L : Int) = ⟨0, by omega⟩ := by
    have hlt : n < 2 ^ L := lt_two_pow_bitLen n
    rw [init_tape_nat M n L, ite_eq_right (by omega : ¬ (2 ^ L ≤ n))]
  have hscan := div_scan_right a M (M.init n).tape L hdig hblk L (Nat.le_refl L); rw [Nat.sub_self] at hscan
  have hHL : n / 2 ^ L = 0 := Nat.div_eq_of_lt (lt_two_pow_bitLen n)
  have hgeL : ∀ i : Int, (L : Int) ≤ i → (M.init n).tape i = (M.init (n / divDenom a)).tape i := fun i hi => by
    have hi_eq : i = ((i.toNat : Nat) : Int) := by omega
    have hlt1 : n < 2 ^ i.toNat := Nat.lt_of_lt_of_le (lt_two_pow_bitLen n) (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt2 : n / divDenom a < 2 ^ i.toNat := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt1
    rw [hi_eq, init_tape_nat M n i.toNat, init_tape_nat M (n / divDenom a) i.toNat, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hwalk := div_walk_left a M n L (M.init n).tape (Nat.le_refl L) (fun _ _ => rfl) hgeL; dsimp only at hwalk
  have hst1 : (⟨1 + 2 * ((n / 2 ^ L) % divDenom a) + (if 0 < (n / 2 ^ L) / divDenom a then 1 else 0), by have := Nat.mod_lt (n / 2 ^ L) (show 0 < divDenom a by dsimp only [divDenom]; omega); dsimp only [divMachine]; split <;> omega⟩ : Fin ((divMachine a M).q + 1)) =
      ⟨1, by dsimp only [divMachine, divDenom]; omega⟩ := by apply Fin.ext; simp [hHL]
  rw [hst1] at hwalk
  have hemb := runFrom_embed (M := M) (M' := divMachine a M)
    (fun p => ⟨2 * divDenom a + 1 + p.val, by dsimp only [divMachine]; have := p.isLt; omega⟩) (fun sym => sym)
    (fun p sym => by
      dsimp only [divMachine]
      rw [ite_eq_right (by dsimp only [divDenom]; omega : 2 * divDenom a + 1 + p.val ≠ 0), ite_eq_right (by omega : ¬ (2 * divDenom a + 1 + p.val ≤ 2 * divDenom a))]
      have hmp : (⟨min (2 * divDenom a + 1 + p.val - (2 * divDenom a + 1)) M.q, by omega⟩ : Fin (M.q + 1)) = p := by apply Fin.ext; dsimp only; have := p.isLt; omega
      generalize hres : M.δ p sym = res
      rcases res with b | ⟨p', a', d⟩ <;> rw [hmp, hres]) (T (n / a)) (M.init (n / a))
  have hrun_M : runFrom (M.init (n / a)) (T (n / a)) = .inl (g (n / a)) := by rw [← run_eq_runFrom]; exact hM (n / a)
  rw [hrun_M] at hemb; have htot : T (n / a) + 2 * L + 2 = (L + 1) + ((L + 1) + T (n / a)) := by omega
  have hinit_eq : (divMachine a M).init n = ⟨⟨0, Nat.succ_pos _⟩, (0 : Nat), (M.init n).tape⟩ := rfl
  have htape_d : (M.init (n / divDenom a)).tape = (M.init (n / a)).tape := by rw [hd_eq]
  rw [hinit_eq, htot, runFrom_chain hscan, runFrom_chain hwalk, htape_d]
  exact hemb

private theorem modEq_scan_right (a r : Nat) (tp : Int → Fin ((modEqMachine a r).s + 3)) (L : Nat)
    (hdig : ∀ j : Nat, j < L → (tp (j : Int)).val = 1 ∨ (tp (j : Int)).val = 2) (hblk : tp (L : Int) = ⟨0, by omega⟩) :
    ∀ m : Nat, m ≤ L → runFrom (M := modEqMachine a r) ⟨⟨0, Nat.succ_pos _⟩, ((L - m : Nat) : Int), tp⟩ (m + 1) =
      .inr ⟨⟨1, by dsimp only [modEqMachine, divDenom]; omega⟩, (L : Int) - 1, tp⟩ := by
  intro m; induction m with
  | zero =>
    intro _; rw [Nat.sub_zero]
    have hδ : (modEqMachine a r).δ ⟨0, Nat.succ_pos _⟩ (tp (L : Int)) =
        .inr (⟨1, by dsimp only [modEqMachine, divDenom]; omega⟩, ⟨0, by omega⟩, .left) := by
      rw [hblk]; dsimp only [modEqMachine]
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ (0 = 1 ∨ 0 = 2)), ite_eq_left rfl]
    rw [step_of_delta _ hδ]; dsimp only [applyDelta, Move.apply]
    refine cfg_inr_eq rfl rfl (funext fun i => ?_); dsimp only
    by_cases hi : i = (L : Int)
    · rw [ite_eq_left hi, hi, hblk]
    · rw [ite_eq_right hi]
  | succ m ih =>
    intro hm; let j := L - (m + 1); have hjL : j < L := by omega
    have hδ : (modEqMachine a r).δ ⟨0, Nat.succ_pos _⟩ (tp (j : Int)) = .inr (⟨0, Nat.succ_pos _⟩, tp (j : Int), .right) := by
      dsimp only [modEqMachine]; rw [ite_eq_left rfl, ite_eq_left (hdig j hjL)]
    have hstep1 : runFrom (M := modEqMachine a r) ⟨⟨0, Nat.succ_pos _⟩, (j : Int), tp⟩ 1 = .inr ⟨⟨0, Nat.succ_pos _⟩, ((L - m : Nat) : Int), tp⟩ := by
      rw [step_of_delta _ hδ]; dsimp only [applyDelta, Move.apply]
      refine cfg_inr_eq rfl (by dsimp only; omega) (funext fun i => ?_); dsimp only
      by_cases hi : i = (j : Int)
      · rw [ite_eq_left hi, hi]
      · rw [ite_eq_right hi]
    have hchain := runFrom_chain (t2 := m + 1) hstep1; rw [show 1 + (m + 1) = m + 1 + 1 by omega] at hchain
    dsimp only [j] at hchain; rw [hchain]; exact ih (by omega)

private theorem modEq_walk_left (a r n : Nat) :
    let d := divDenom a
    ∀ j : Nat, j ≤ Rule30Problem3Bounds.bitLen n →
      let H := n / 2 ^ j; let stIdx := 1 + 2 * (H % d) + (if 0 < H / d then 1 else 0)
      runFrom (M := modEqMachine a r) ⟨⟨stIdx, by dsimp only [stIdx, modEqMachine]; have := Nat.mod_lt H (show 0 < d by dsimp only [d, divDenom]; omega); split <;> omega⟩, (j : Int) - 1, ((modEqMachine a r).init n).tape⟩ (j + 1) =
      .inl (decide (n % d = r)) := by
  dsimp only; intro j; induction j with
  | zero =>
    intro _; have hrem_lt : (n / 2 ^ 0) % divDenom a < divDenom a := Nat.mod_lt _ (by dsimp only [divDenom]; omega)
    let st0 : Fin ((modEqMachine a r).q + 1) :=
      ⟨1 + 2 * ((n / 2 ^ 0) % divDenom a) + (if 0 < (n / 2 ^ 0) / divDenom a then 1 else 0),
       by dsimp only [modEqMachine]; split <;> omega⟩
    have htp_m1 : ((modEqMachine a r).init n).tape (((0 : Nat) : Int) - 1) = ⟨0, by omega⟩ := by simp [Machine.init]
    have hdiv2 : (st0.val - 1) / 2 = n % divDenom a := by
      dsimp only [st0]; rw [Nat.pow_zero, Nat.div_one]; by_cases hpos : 0 < n / divDenom a <;> simp [hpos] <;> omega
    have hδ : (modEqMachine a r).δ st0 (((modEqMachine a r).init n).tape (((0 : Nat) : Int) - 1)) =
        .inl (decide (n % divDenom a = r)) := by
      rw [htp_m1]; dsimp only [modEqMachine]
      have hne0 : st0.val ≠ 0 := by dsimp only [st0]; split <;> omega
      rw [ite_eq_right hne0, ite_eq_right (by omega : ¬ (0 = 1 ∨ 0 = 2)), ite_eq_left rfl, hdiv2,
          Nat.min_eq_left (by rw [Nat.pow_zero, Nat.div_one] at hrem_lt; omega)]
    change runFrom (M := modEqMachine a r) ⟨st0, ((0 : Nat) : Int) - 1, ((modEqMachine a r).init n).tape⟩ 1 = _
    rw [step_of_delta _ hδ]
  | succ j ih =>
    intro hjL; let d := divDenom a; have hd1 : 1 ≤ d := by dsimp only [d, divDenom]; omega
    let H := n / 2 ^ (j + 1); have hrem_lt : H % d < d := Nat.mod_lt H (by omega)
    have h2j_le : 2 ^ j ≤ n := two_pow_le_of_lt_bitLen (by omega)
    let bit : Nat := if n.testBit j then 1 else 0; have hbit_le : bit ≤ 1 := by dsimp only [bit]; split <;> omega
    have hHj : n / 2 ^ j = 2 * H + bit := div_two_pow_decomp n j
    obtain ⟨hst_spec, _⟩ := divStep_spec d H bit hd1 hbit_le
    let stIdx := 1 + 2 * (H % d) + (if 0 < H / d then 1 else 0)
    let stIdx' := 1 + 2 * ((n / 2 ^ j) % d) + (if 0 < (n / 2 ^ j) / d then 1 else 0)
    let stCur : Fin ((modEqMachine a r).q + 1) := ⟨stIdx, by dsimp only [stIdx, modEqMachine]; split <;> omega⟩
    let stNxt : Fin ((modEqMachine a r).q + 1) := ⟨stIdx', by dsimp only [stIdx', modEqMachine]; have := Nat.mod_lt (n / 2 ^ j) (by omega : 0 < d); split <;> omega⟩
    let tp := ((modEqMachine a r).init n).tape
    let hd_j : Int := ((j + 1 : Nat) : Int) - 1
    have hhd_eq : hd_j = (j : Int) := by omega
    have htpj : tp hd_j = if n.testBit j then ⟨2, by omega⟩ else ⟨1, by omega⟩ := by
      rw [hhd_eq]; dsimp only [tp]; rw [init_tape_nat (modEqMachine a r) n j, ite_eq_left h2j_le]
    have hδ : (modEqMachine a r).δ stCur (tp hd_j) = .inr (stNxt, tp hd_j, .left) := by
      cases htb : n.testBit j
      · have hbit0 : (if (1 : Nat) = 2 then 1 else 0) = bit := by simp [bit, htb]
        have htpj0 : tp hd_j = ⟨1, by omega⟩ := by rw [htpj, htb, ite_eq_right Bool.false_ne_true]
        rw [htpj0]; dsimp only [modEqMachine, stCur]
        rw [ite_eq_right (by dsimp only [stIdx]; split <;> omega), ite_eq_left (by omega : 1 = 1 ∨ 1 = 2)]
        congr 1; apply Prod.ext
        · apply Fin.ext; change divStepSt d (stIdx - 1) (if (1 : Nat) = 2 then 1 else 0) = stIdx'
          rw [hbit0, hst_spec, ← hHj]
        · rfl
      · have hbit1 : (if (2 : Nat) = 2 then 1 else 0) = bit := by simp [bit, htb]
        have htpj1 : tp hd_j = ⟨2, by omega⟩ := by rw [htpj, htb, ite_eq_left rfl]
        rw [htpj1]; dsimp only [modEqMachine, stCur]
        rw [ite_eq_right (by dsimp only [stIdx]; split <;> omega), ite_eq_left (by omega : 2 = 1 ∨ 2 = 2)]
        congr 1; apply Prod.ext
        · apply Fin.ext; change divStepSt d (stIdx - 1) (if (2 : Nat) = 2 then 1 else 0) = stIdx'
          rw [hbit1, hst_spec, ← hHj]
        · rfl
    have hstep1 : runFrom (M := modEqMachine a r) ⟨stCur, hd_j, tp⟩ 1 = .inr ⟨stNxt, (j : Int) - 1, tp⟩ := by
      rw [step_of_delta _ hδ]; dsimp only [applyDelta, Move.apply]
      refine cfg_inr_eq rfl (by dsimp only; omega) (funext fun i => ?_); dsimp only
      by_cases hi : i = hd_j
      · rw [ite_eq_left hi, hi]
      · rw [ite_eq_right hi]
    have hchain := runFrom_chain (t2 := j + 1) hstep1; rw [show 1 + (j + 1) = j + 1 + 1 by omega] at hchain; rw [hchain]; exact ih (by omega)

theorem computes_modEqMachine (a r : Nat) (ha : 1 ≤ a) : Computes (modEqMachine a r) (fun n => decide (n % a = r)) (fun n => 2 * Rule30Problem3Bounds.bitLen n + 2) := by
  intro n; have hd_eq : divDenom a = a := Nat.max_eq_left ha; let L := Rule30Problem3Bounds.bitLen n; let tp := ((modEqMachine a r).init n).tape
  change (modEqMachine a r).run n (2 * L + 2) = .inl (decide (n % a = r)); rw [run_eq_runFrom]
  have hdig : ∀ j : Nat, j < L → (tp (j : Int)).val = 1 ∨ (tp (j : Int)).val = 2 := fun j hj => by
    dsimp only [tp]; rw [init_tape_nat (modEqMachine a r) n j, ite_eq_left (two_pow_le_of_lt_bitLen hj)]
    cases n.testBit j
    · rw [ite_eq_right Bool.false_ne_true]; exact Or.inl rfl
    · rw [ite_eq_left rfl]; exact Or.inr rfl
  have hblk : tp (L : Int) = ⟨0, by omega⟩ := by
    have hlt : n < 2 ^ L := lt_two_pow_bitLen n
    dsimp only [tp]; rw [init_tape_nat (modEqMachine a r) n L, ite_eq_right (by omega : ¬ (2 ^ L ≤ n))]
  have hscan := modEq_scan_right a r tp L hdig hblk L (Nat.le_refl L); rw [Nat.sub_self] at hscan
  have hHL : n / 2 ^ L = 0 := Nat.div_eq_of_lt (lt_two_pow_bitLen n)
  have hwalk := modEq_walk_left a r n L (Nat.le_refl L); dsimp only at hwalk
  have hst1 : (⟨1 + 2 * ((n / 2 ^ L) % divDenom a) + (if 0 < (n / 2 ^ L) / divDenom a then 1 else 0), by have := Nat.mod_lt (n / 2 ^ L) (show 0 < divDenom a by dsimp only [divDenom]; omega); dsimp only [modEqMachine]; split <;> omega⟩ : Fin ((modEqMachine a r).q + 1)) =
      ⟨1, by dsimp only [modEqMachine, divDenom]; omega⟩ := by apply Fin.ext; simp [hHL]
  rw [hst1] at hwalk; have htot : 2 * L + 2 = (L + 1) + (L + 1) := by omega
  have hinit_eq : (modEqMachine a r).init n = ⟨⟨0, Nat.succ_pos _⟩, (0 : Nat), tp⟩ := rfl
  rw [hinit_eq, htot, runFrom_chain hscan, hwalk, hd_eq]

private theorem not_hard_div_of_not_hard {g : Nat → Bool} (a : Nat) (ha : 1 ≤ a) :
    (¬ HardLinear g → ¬ HardLinear (fun n => g (n / a))) ∧ (¬ HardSublinear g → ¬ HardSublinear (fun n => g (n / a))) ∧ (¬ HardRobust g → ¬ HardRobust (fun n => g (n / a))) := by
  have hmul_div : ∀ K0 n : Nat, a * K0 ≤ n → K0 ≤ n / a := fun K0 n hle => by
    have heq : (K0 * a + 0) / a = K0 := (Rule30Problem3Bounds.mul_add_div_mod (N := a) (r := K0) (u := 0) (by omega)).1; rw [Nat.add_zero, Nat.mul_comm K0 a] at heq; rw [← heq]; exact Nat.div_le_div_right hle
  refine ⟨?_, ?_, ?_⟩
  · intro hng hhard; obtain ⟨M, C, hM⟩ := Classical.byContradiction fun h => hng h
    exact hhard ⟨divMachine a M, C + 2, (computes_divMachine a ha hM).mono fun n => by
      have := Nat.div_le_self n a; have := (show Rule30Problem3Bounds.bitLen n ≤ n by rw [← tr_bitLen_eq]; exact bitLen_le_self n); have := Nat.mul_le_mul_left C (show n / a + 1 ≤ n + 1 by omega); rw [Nat.add_mul]; omega⟩
  · intro hng hhard; obtain ⟨M, T, hM, ho⟩ := Classical.byContradiction fun h => hng h
    refine hhard ⟨divMachine a M, fun n => T (n / a) + 2 * Rule30Problem3Bounds.bitLen n + 2, computes_divMachine a ha hM, fun k => ?_⟩
    obtain ⟨K0, hK0⟩ := ho (2 * (k + 1)); obtain ⟨N₂, hN₂⟩ := mul_bitLen_le 2 2 (2 * (k + 1))
    refine ⟨max (a * K0) N₂, fun n hn => ?_⟩
    have h1 := Nat.le_trans (hK0 (n / a) (hmul_div K0 n (Nat.le_trans (Nat.le_max_left _ _) hn))) (Nat.div_le_self n a)
    have h2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hk_tot : k * (T (n / a) + (2 * Rule30Problem3Bounds.bitLen n + 2)) ≤ (k + 1) * T (n / a) + (k + 1) * (2 * Rule30Problem3Bounds.bitLen n + 2) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ (by omega)
    have hd1 : 2 * ((k + 1) * T (n / a)) = (2 * (k + 1)) * T (n / a) := (Nat.mul_assoc 2 (k + 1) _).symm
    have hd2 : 2 * ((k + 1) * (2 * Rule30Problem3Bounds.bitLen n + 2)) = (2 * (k + 1)) * (2 * Rule30Problem3Bounds.bitLen n + 2) := (Nat.mul_assoc 2 (k + 1) _).symm
    dsimp only; rw [Nat.add_assoc]; omega
  · intro hng hhard; obtain ⟨M, T, hM, ho⟩ := Classical.byContradiction fun h => hng h
    refine hhard ⟨divMachine a M, fun n => T (n / a) + 2 * Rule30Problem3Bounds.bitLen n + 2, computes_divMachine a ha hM, fun k => ?_⟩
    obtain ⟨K0, hK0⟩ := ho (k + 1); obtain ⟨N₂, hN₂⟩ := (by simpa only [tr_bitLen_eq] using bitLen_n_o1 2 2 (k + 1))
    refine ⟨max (max (a * K0) N₂) ((2 ^ k) ^ (k + 1) + 2), fun n hn => ?_⟩
    have h1 := Nat.le_trans (hK0 (n / a) (hmul_div K0 n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hn)))) (Nat.div_le_self n a)
    have h2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hn))
    have h2pow : (2 ^ k) ^ (k + 1) ≤ n := Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans (Nat.le_max_right _ _) hn)
    let m := max (T (n / a)) (2 * Rule30Problem3Bounds.bitLen n + 2)
    have hmk : m ^ (k + 1) ≤ n := by
      rcases Nat.le_total (T (n / a)) (2 * Rule30Problem3Bounds.bitLen n + 2) with hle | hge
      · rw [show m = 2 * Rule30Problem3Bounds.bitLen n + 2 from Nat.max_eq_right hle]; exact h2
      · rw [show m = T (n / a) from Nat.max_eq_left hge]; exact h1
    have hbase : T (n / a) + 2 * Rule30Problem3Bounds.bitLen n + 2 ≤ 2 * m := by
      have := Nat.le_max_left (T (n / a)) (2 * Rule30Problem3Bounds.bitLen n + 2); have := Nat.le_max_right (T (n / a)) (2 * Rule30Problem3Bounds.bitLen n + 2); omega
    have hpow := pow_mono_left hbase k; dsimp only; rw [Nat.mul_pow] at hpow
    rcases Nat.le_total (2 ^ k) m with h2m | hm2
    · have hp := Nat.mul_le_mul_right (m ^ k) h2m; rw [Nat.mul_comm m (m ^ k), ← Nat.pow_succ] at hp; exact Nat.le_trans hpow (Nat.le_trans hp hmk)
    · have hp := Nat.mul_le_mul_left (2 ^ k) (pow_mono_left hm2 k); rw [Nat.mul_comm (2 ^ k) ((2 ^ k) ^ k), ← Nat.pow_succ] at hp; exact Nat.le_trans hpow (Nat.le_trans hp h2pow)

private def residueMux (a : Nat) (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | m + 1, n => residueMux a f m n || (decide (n % a = m) && f (a * (n / a) + m))

private theorem residueMux_eq_of_lt (a : Nat) (f : Nat → Bool) : ∀ (m n : Nat), residueMux a f m n = if n % a < m then f (a * (n / a) + (n % a)) else false
  | 0, _ => by simp [residueMux]
  | m + 1, n => by
    dsimp only [residueMux]; rw [residueMux_eq_of_lt a f m n]
    by_cases hlt : n % a < m
    · rw [ite_eq_left hlt, decide_eq_false (by omega : n % a ≠ m), Bool.false_and, Bool.or_false, ite_eq_left (by omega : n % a < m + 1)]
    · rw [ite_eq_right hlt, Bool.false_or]
      by_cases heq : n % a = m
      · rw [decide_eq_true heq, Bool.true_and, ite_eq_left (by omega : n % a < m + 1), heq]
      · rw [decide_eq_false heq, Bool.false_and, ite_eq_right (by omega : ¬ n % a < m + 1)]

private theorem exists_hard_residue_of_hard (f : Nat → Bool) (a : Nat) (ha : 1 ≤ a) :
    (HardLinear f → ∃ r < a, HardLinear (fun k => f (a * k + r))) ∧
    (HardSublinear f → ∃ r < a, HardSublinear (fun k => f (a * k + r))) ∧
    (HardRobust f → ∃ r < a, HardRobust (fun k => f (a * k + r))) := by
  have hfalse_nh := not_hard_of_const_bound (computes_dyadicMachine (f := fun _ => false) (k := 0) fun _ _ => rfl)
  have hmux_nh : ∀ m : Nat, m ≤ a →
      ((∀ r < m, ¬ HardLinear (fun k => f (a * k + r))) → ¬ HardLinear (residueMux a f m)) ∧
      ((∀ r < m, ¬ HardSublinear (fun k => f (a * k + r))) → ¬ HardSublinear (residueMux a f m)) ∧
      ((∀ r < m, ¬ HardRobust (fun k => f (a * k + r))) → ¬ HardRobust (residueMux a f m)) := by
    intro m; induction m with
    | zero => intro _; exact ⟨fun _ => hfalse_nh.1, fun _ => hfalse_nh.2.1, fun _ => hfalse_nh.2.2⟩
    | succ m ih =>
      intro hma; obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
      have hmod_nh := not_hard_of_bitLen_bound (A := 2) (B := 2) (computes_modEqMachine a m ha)
      obtain ⟨or1, or2, or3⟩ := hard_of_binary_op (fun x y => x || y) (residueMux a f m) (fun n => decide (n % a = m) && f (a * (n / a) + m))
      obtain ⟨an1, an2, an3⟩ := hard_of_binary_op (fun x y => x && y) (fun n => decide (n % a = m)) (fun n => f (a * (n / a) + m))
      obtain ⟨dv1, dv2, dv3⟩ := not_hard_div_of_not_hard (g := fun k => f (a * k + m)) a ha
      exact ⟨fun hall h => (or1 h).elim (ih1 fun r hr => hall r (by omega)) fun h2 => (an1 h2).elim hmod_nh.1 (dv1 (hall m (by omega))),
             fun hall h => (or2 h).elim (ih2 fun r hr => hall r (by omega)) fun h2 => (an2 h2).elim hmod_nh.2.1 (dv2 (hall m (by omega))),
             fun hall h => (or3 h).elim (ih3 fun r hr => hall r (by omega)) fun h2 => (an3 h2).elim hmod_nh.2.2 (dv3 (hall m (by omega)))⟩
  have hmux_eq : residueMux a f a = f := funext fun n => by rw [residueMux_eq_of_lt, ite_eq_left (Nat.mod_lt n (by omega)), Nat.div_add_mod n a]
  obtain ⟨m1, m2, m3⟩ := hmux_nh a (Nat.le_refl a); rw [hmux_eq] at m1 m2 m3
  exact ⟨fun hf => Classical.byContradiction fun hno => m1 (fun r hr h => hno ⟨r, hr, h⟩) hf,
         fun hf => Classical.byContradiction fun hno => m2 (fun r hr h => hno ⟨r, hr, h⟩) hf,
         fun hf => Classical.byContradiction fun hno => m3 (fun r hr h => hno ⟨r, hr, h⟩) hf⟩

/-- Two-way hardness equivalences between `f` and its affine residue classes `k ↦ f (a * k + r)`
(`r < a`, `a >= 1`), together with the compiler correctness of `mulAddMachine` and `divMachine`. -/
theorem affine_stride_hardness_iff :
    (∀ (a r : Nat), 1 ≤ a → ∀ (M : Machine) (f : Nat → Bool) (T : Nat → Nat), Computes M f T →
      Computes (mulAddMachine a r M) (fun t => f (a * t + r)) (fun t => T (a * t + r) + 2 * Rule30Problem3Bounds.bitLen (a * t + r) + 2)) ∧
    (∀ (a : Nat), 1 ≤ a → ∀ (M : Machine) (g : Nat → Bool) (T : Nat → Nat), Computes M g T →
      Computes (divMachine a M) (fun n => g (n / a)) (fun n => T (n / a) + 2 * Rule30Problem3Bounds.bitLen n + 2)) ∧
    (∀ (a : Nat) (f : Nat → Bool), 1 ≤ a →
      (HardLinear f ↔ ∃ r < a, HardLinear (fun k => f (a * k + r))) ∧
      (HardSublinear f ↔ ∃ r < a, HardSublinear (fun k => f (a * k + r))) ∧
      (HardRobust f ↔ ∃ r < a, HardRobust (fun k => f (a * k + r)))) ∧
    (∀ (a : Nat), 1 ≤ a →
      (Problem3 ↔ ∃ r < a, HardLinear (fun k => center (a * k + r))) ∧
      (Problem3Verbal ↔ ∃ r < a, HardSublinear (fun k => center (a * k + r))) ∧
      (Problem3Robust ↔ ∃ r < a, HardRobust (fun k => center (a * k + r)))) := by
  refine ⟨fun a r ha _ _ _ hM => computes_mulAddMachine a r ha hM, fun a ha _ _ _ hM => computes_divMachine a ha hM, fun a f ha => ?_, fun a ha => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := exists_hard_residue_of_hard f a ha
    exact ⟨⟨e1, fun ⟨r, _, hr⟩ => (hard_of_residue_hard f a r ha).1 hr⟩,
           ⟨e2, fun ⟨r, _, hr⟩ => (hard_of_residue_hard f a r ha).2.1 hr⟩,
           ⟨e3, fun ⟨r, _, hr⟩ => (hard_of_residue_hard f a r ha).2.2 hr⟩⟩
  · obtain ⟨e1, e2, e3⟩ := exists_hard_residue_of_hard center a ha
    exact ⟨⟨e1, fun ⟨r, _, hr⟩ => (hard_of_residue_hard center a r ha).1 hr⟩,
           ⟨e2, fun ⟨r, _, hr⟩ => (hard_of_residue_hard center a r ha).2.1 hr⟩,
           ⟨e3, fun ⟨r, _, hr⟩ => (hard_of_residue_hard center a r ha).2.2 hr⟩⟩

/-! ### 3. Eastward Hardness Implications Along Rays of Slope `p/q` (`|p| < q`) -/

private theorem rayPos_step_eq (p : Int) (q : Nat) (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) (t : Nat) :
    rayPos p q x0 (t + 1) - rayPos p q x0 t = -1 ∨ rayPos p q x0 (t + 1) - rayPos p q x0 t = 0 ∨ rayPos p q x0 (t + 1) - rayPos p q x0 t = 1 := by
  have := (subluminal_ray_shift_and_anchor_window p q hq hlo hhi x0).2.1 t; omega

private abbrev rayNeighborOr (p : Int) (q : Nat) (x0 : Int) (n : Nat) : Bool :=
  cellWorldline p q (x0 + 1) n || cellWorldline p q (x0 + 2) n

private theorem ray_west_step (p : Int) (q : Nat) (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) (t : Nat) :
    let d := rayPos p q x0 (t + 1) - rayPos p q x0 t
    cellWorldline p q x0 t =
      if d = 0 then xor (cellWorldline p q (x0 + 1) (t + 1)) (rayNeighborOr p q x0 t)
      else if d = -1 then xor (cellWorldline p q (x0 + 2) (t + 1)) (rayNeighborOr p q x0 t)
      else xor (cellWorldline p q x0 (t + 1)) (rayNeighborOr p q x0 t) := by
  dsimp only [cellWorldline, rayNeighborOr]
  rcases rayPos_step_eq p q hq hlo hhi x0 t with hd | hd | hd
  · rw [ite_eq_right (by omega), ite_eq_left hd]
    have h0 : rayPos p q x0 t = rayPos p q (x0 + 2) (t + 1) - 1 := by dsimp only [rayPos] at *; omega
    have h1 : rayPos p q (x0 + 1) t = rayPos p q (x0 + 2) (t + 1) := by dsimp only [rayPos] at *; omega
    have h2 : rayPos p q (x0 + 2) t = rayPos p q (x0 + 2) (t + 1) + 1 := by dsimp only [rayPos] at *; omega
    rw [h0, h1, h2]; exact cell_west_step t (rayPos p q (x0 + 2) (t + 1))
  · rw [ite_eq_left hd]
    have h0 : rayPos p q x0 t = rayPos p q (x0 + 1) (t + 1) - 1 := by dsimp only [rayPos] at *; omega
    have h1 : rayPos p q (x0 + 1) t = rayPos p q (x0 + 1) (t + 1) := by dsimp only [rayPos] at *; omega
    have h2 : rayPos p q (x0 + 2) t = rayPos p q (x0 + 1) (t + 1) + 1 := by dsimp only [rayPos] at *; omega
    rw [h0, h1, h2]; exact cell_west_step t (rayPos p q (x0 + 1) (t + 1))
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have h0 : rayPos p q x0 t = rayPos p q x0 (t + 1) - 1 := by dsimp only [rayPos] at *; omega
    have h1 : rayPos p q (x0 + 1) t = rayPos p q x0 (t + 1) := by dsimp only [rayPos] at *; omega
    have h2 : rayPos p q (x0 + 2) t = rayPos p q x0 (t + 1) + 1 := by dsimp only [rayPos] at *; omega
    rw [h0, h1, h2]; exact cell_west_step t (rayPos p q x0 (t + 1))

private def rayUnroll (p : Int) (q : Nat) (x0 : Int) (t0 : Nat) : Nat → Nat → Bool
  | 0, n => cellWorldline p q x0 n
  | f + 1, n =>
    let d := rayPos p q x0 (t0 + 1) - rayPos p q x0 t0
    if d = 0 then xor (cellWorldline p q (x0 + 1) (n + 1)) (rayNeighborOr p q x0 n)
    else if d = -1 then xor (cellWorldline p q (x0 + 2) (n + 1)) (rayNeighborOr p q x0 n)
    else xor (rayUnroll p q x0 (t0 + 1) f (n + 1)) (rayNeighborOr p q x0 n)

private theorem rayUnroll_eq_ray (p : Int) (q : Nat) (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) :
    ∀ (f t0 n s : Nat), t0 ≤ s → s < t0 + f → rayPos p q x0 (s + 1) ≤ rayPos p q x0 s →
      (∀ j : Nat, j < f → rayPos p q x0 (n + j + 1) - rayPos p q x0 (n + j) = rayPos p q x0 (t0 + j + 1) - rayPos p q x0 (t0 + j)) →
      rayUnroll p q x0 t0 f n = cellWorldline p q x0 n := by
  intro f; induction f with
  | zero => intro t0 _n s hs1 hs2 _lanc _hstep; omega
  | succ f ih =>
    intro t0 n s hs1 hs2 lanc hstep; dsimp only [rayUnroll]
    have hd_eq : rayPos p q x0 (n + 1) - rayPos p q x0 n = rayPos p q x0 (t0 + 1) - rayPos p q x0 t0 := by
      have h0 := hstep 0 (Nat.succ_pos f); rwa [Nat.add_zero, Nat.add_zero] at h0
    have hwest := ray_west_step p q hq hlo hhi x0 n; dsimp only at hwest; rw [hd_eq] at hwest
    by_cases hd0 : rayPos p q x0 (t0 + 1) - rayPos p q x0 t0 = 0
    · rw [ite_eq_left hd0]; rw [ite_eq_left hd0] at hwest; exact hwest.symm
    · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hwest
      by_cases hdm1 : rayPos p q x0 (t0 + 1) - rayPos p q x0 t0 = -1
      · rw [ite_eq_left hdm1]; rw [ite_eq_left hdm1] at hwest; exact hwest.symm
      · rw [ite_eq_right hdm1]; rw [ite_eq_right hdm1] at hwest
        have htri := rayPos_step_eq p q hq hlo hhi x0 t0
        have hs_ne : s ≠ t0 := by intro h; subst h; omega
        have hrec := ih (t0 + 1) (n + 1) s (by omega) (by omega) lanc fun j hj => by
          rw [show n + 1 + j = n + (j + 1) by omega, show t0 + 1 + j = t0 + (j + 1) by omega]; exact hstep (j + 1) (by omega)
        rw [hrec]; exact hwest.symm

private theorem not_hard_xor_shift1 {g1 g2 : Nat → Bool} :
    (¬ HardLinear g1 → ¬ HardLinear g2 → ¬ HardLinear (fun n => xor (g1 (n + 1)) (g2 n))) ∧
    (¬ HardSublinear g1 → ¬ HardSublinear g2 → ¬ HardSublinear (fun n => xor (g1 (n + 1)) (g2 n))) ∧
    (¬ HardRobust g1 → ¬ HardRobust g2 → ¬ HardRobust (fun n => xor (g1 (n + 1)) (g2 n))) := by
  obtain ⟨s1, s2, s3⟩ := hard_shift_and_eventually_eq_iff.1 g1 1
  obtain ⟨c1, c2, c3⟩ := hard_of_binary_op xor (fun n => g1 (n + 1)) g2
  exact ⟨fun h1 h2 h => (c1 h).elim (fun hs => h1 (s1.1 hs)) h2,
         fun h1 h2 h => (c2 h).elim (fun hs => h1 (s2.1 hs)) h2,
         fun h1 h2 h => (c3 h).elim (fun hs => h1 (s3.1 hs)) h2⟩

private theorem rayUnroll_not_hard (p : Int) (q : Nat) (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) :
    ∀ (f t0 s : Nat), t0 ≤ s → s < t0 + f → rayPos p q x0 (s + 1) ≤ rayPos p q x0 s →
      (¬ HardLinear (cellWorldline p q (x0 + 1)) → ¬ HardLinear (rayNeighborOr p q x0) →
        ((∃ t, rayPos p q x0 (t + 1) - rayPos p q x0 t = -1) → ¬ HardLinear (cellWorldline p q (x0 + 2))) → ¬ HardLinear (rayUnroll p q x0 t0 f)) ∧
      (¬ HardSublinear (cellWorldline p q (x0 + 1)) → ¬ HardSublinear (rayNeighborOr p q x0) →
        ((∃ t, rayPos p q x0 (t + 1) - rayPos p q x0 t = -1) → ¬ HardSublinear (cellWorldline p q (x0 + 2))) → ¬ HardSublinear (rayUnroll p q x0 t0 f)) ∧
      (¬ HardRobust (cellWorldline p q (x0 + 1)) → ¬ HardRobust (rayNeighborOr p q x0) →
        ((∃ t, rayPos p q x0 (t + 1) - rayPos p q x0 t = -1) → ¬ HardRobust (cellWorldline p q (x0 + 2))) → ¬ HardRobust (rayUnroll p q x0 t0 f)) := by
  intro f; induction f with
  | zero => intro t0 s hs1 hs2 _lanc; omega
  | succ f ih =>
    intro t0 s hs1 hs2 lanc
    by_cases hd0 : rayPos p q x0 (t0 + 1) - rayPos p q x0 t0 = 0
    · have hfn : rayUnroll p q x0 t0 (f + 1) = fun n => xor (cellWorldline p q (x0 + 1) (n + 1)) (rayNeighborOr p q x0 n) := by
        funext n; dsimp only [rayUnroll]; rw [ite_eq_left hd0]
      rw [hfn]; exact ⟨fun h1 hB _ => not_hard_xor_shift1.1 h1 hB, fun h1 hB _ => not_hard_xor_shift1.2.1 h1 hB, fun h1 hB _ => not_hard_xor_shift1.2.2 h1 hB⟩
    · by_cases hdm1 : rayPos p q x0 (t0 + 1) - rayPos p q x0 t0 = -1
      · have hfn : rayUnroll p q x0 t0 (f + 1) = fun n => xor (cellWorldline p q (x0 + 2) (n + 1)) (rayNeighborOr p q x0 n) := by
          funext n; dsimp only [rayUnroll]; rw [ite_eq_right hd0, ite_eq_left hdm1]
        rw [hfn]; exact ⟨fun _ hB h2 => not_hard_xor_shift1.1 (h2 ⟨t0, hdm1⟩) hB, fun _ hB h2 => not_hard_xor_shift1.2.1 (h2 ⟨t0, hdm1⟩) hB, fun _ hB h2 => not_hard_xor_shift1.2.2 (h2 ⟨t0, hdm1⟩) hB⟩
      · have htri := rayPos_step_eq p q hq hlo hhi x0 t0
        have hs_ne : s ≠ t0 := by intro h; subst h; omega
        obtain ⟨ih1, ih2, ih3⟩ := ih (t0 + 1) s (by omega) (by omega) lanc
        have hfn : rayUnroll p q x0 t0 (f + 1) = fun n => xor (rayUnroll p q x0 (t0 + 1) f (n + 1)) (rayNeighborOr p q x0 n) := by
          funext n; dsimp only [rayUnroll]; rw [ite_eq_right hd0, ite_eq_right hdm1]
        rw [hfn]; exact ⟨fun h1 hB h2 => not_hard_xor_shift1.1 (ih1 h1 hB h2) hB, fun h1 hB h2 => not_hard_xor_shift1.2.1 (ih2 h1 hB h2) hB, fun h1 hB h2 => not_hard_xor_shift1.2.2 (ih3 h1 hB h2) hB⟩

private theorem ray_unroll_core (p : Int) (q : Nat) (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) :
    ((HardLinear (cellWorldline p q x0) → ¬ HardLinear (cellWorldline p q (x0 + 1)) → ¬ HardLinear (rayNeighborOr p q x0) →
       ((∃ t, rayPos p q x0 (t + 1) - rayPos p q x0 t = -1) → ¬ HardLinear (cellWorldline p q (x0 + 2))) → False) ∧
     (HardSublinear (cellWorldline p q x0) → ¬ HardSublinear (cellWorldline p q (x0 + 1)) → ¬ HardSublinear (rayNeighborOr p q x0) →
       ((∃ t, rayPos p q x0 (t + 1) - rayPos p q x0 t = -1) → ¬ HardSublinear (cellWorldline p q (x0 + 2))) → False) ∧
     (HardRobust (cellWorldline p q x0) → ¬ HardRobust (cellWorldline p q (x0 + 1)) → ¬ HardRobust (rayNeighborOr p q x0) →
       ((∃ t, rayPos p q x0 (t + 1) - rayPos p q x0 t = -1) → ¬ HardRobust (cellWorldline p q (x0 + 2))) → False)) := by
  have hq1 : 1 ≤ q := by omega
  have hsh := (subluminal_ray_shift_and_anchor_window p q hq hlo hhi x0).1
  have hanch := (subluminal_ray_shift_and_anchor_window p q hq hlo hhi x0).2.2.2
  obtain ⟨e1, e2, e3⟩ := exists_hard_residue_of_hard (cellWorldline p q x0) q hq1
  have hph_eq : ∀ (r s : Nat), r ≤ s → s < r + q → rayPos p q x0 (s + 1) ≤ rayPos p q x0 s →
      (fun k => rayUnroll p q x0 r q (q * k + r)) = (fun k => cellWorldline p q x0 (q * k + r)) := fun r s hs1 hs2 lanc =>
    funext fun k => rayUnroll_eq_ray p q hq hlo hhi x0 q r (q * k + r) s hs1 hs2 lanc fun j _ => by
      have he1 : q * k + r + j + 1 = (r + j + 1) + k * q := by rw [Nat.mul_comm q k]; omega
      have he2 : q * k + r + j = (r + j) + k * q := by rw [Nat.mul_comm q k]; omega
      rw [he1, he2, hsh (r + j + 1) k, hsh (r + j) k]; omega
  refine ⟨fun h0 h1 hB h2 => ?_, fun h0 h1 hB h2 => ?_, fun h0 h1 hB h2 => ?_⟩
  · obtain ⟨r, _, hr⟩ := e1 h0; obtain ⟨s, hs1, hs2, lanc⟩ := hanch r
    have hnh := (rayUnroll_not_hard p q hq hlo hhi x0 q r s hs1 hs2 lanc).1 h1 hB h2
    rw [← hph_eq r s hs1 hs2 lanc] at hr; exact hnh ((hard_of_residue_hard _ q r hq1).1 hr)
  · obtain ⟨r, _, hr⟩ := e2 h0; obtain ⟨s, hs1, hs2, lanc⟩ := hanch r
    have hnh := (rayUnroll_not_hard p q hq hlo hhi x0 q r s hs1 hs2 lanc).2.1 h1 hB h2
    rw [← hph_eq r s hs1 hs2 lanc] at hr; exact hnh ((hard_of_residue_hard _ q r hq1).2.1 hr)
  · obtain ⟨r, _, hr⟩ := e3 h0; obtain ⟨s, hs1, hs2, lanc⟩ := hanch r
    have hnh := (rayUnroll_not_hard p q hq hlo hhi x0 q r s hs1 hs2 lanc).2.2 h1 hB h2
    rw [← hph_eq r s hs1 hs2 lanc] at hr; exact hnh ((hard_of_residue_hard _ q r hq1).2.2 hr)

private theorem ray_hard_step (p : Int) (q : Nat) (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) :
    (HardLinear (cellWorldline p q x0) → HardLinear (cellWorldline p q (x0 + 1)) ∨ HardLinear (cellWorldline p q (x0 + 2))) ∧
    (HardSublinear (cellWorldline p q x0) → HardSublinear (cellWorldline p q (x0 + 1)) ∨ HardSublinear (cellWorldline p q (x0 + 2))) ∧
    (HardRobust (cellWorldline p q x0) → HardRobust (cellWorldline p q (x0 + 1)) ∨ HardRobust (cellWorldline p q (x0 + 2))) := by
  obtain ⟨c1, c2, c3⟩ := ray_unroll_core p q hq hlo hhi x0
  obtain ⟨o1, o2, o3⟩ := hard_of_binary_op (fun a b => a || b) (cellWorldline p q (x0 + 1)) (cellWorldline p q (x0 + 2))
  exact ⟨fun h0 => Classical.byContradiction fun hn => c1 h0 (fun h => hn (Or.inl h)) (fun hB => (o1 hB).elim (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))) (fun _ h => hn (Or.inr h)),
         fun h0 => Classical.byContradiction fun hn => c2 h0 (fun h => hn (Or.inl h)) (fun hB => (o2 hB).elim (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))) (fun _ h => hn (Or.inr h)),
         fun h0 => Classical.byContradiction fun hn => c3 h0 (fun h => hn (Or.inl h)) (fun hB => (o3 hB).elim (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))) (fun _ h => hn (Or.inr h))⟩

/-- One-way eastward hardness implications along a ray of slope `p/q` (`q > 0`, `-q < p < q`):
hardness at offset `x0` implies hardness at offset `x0 + 1` or `x0 + 2` (or the pointwise OR of
offsets `x0 + 1` and `x0 + 2` when `0 <= p < q`), and by iteration at one of `{x0 + k, x0 + k + 1}`
for every `k : Nat`. -/
theorem ray_hard_imp_east_neighbor (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) :
    (HardLinear (cellWorldline p q x0) → HardLinear (cellWorldline p q (x0 + 1)) ∨ HardLinear (cellWorldline p q (x0 + 2))) ∧
    (HardSublinear (cellWorldline p q x0) → HardSublinear (cellWorldline p q (x0 + 1)) ∨ HardSublinear (cellWorldline p q (x0 + 2))) ∧
    (HardRobust (cellWorldline p q x0) → HardRobust (cellWorldline p q (x0 + 1)) ∨ HardRobust (cellWorldline p q (x0 + 2))) ∧
    (0 ≤ p →
      (HardLinear (cellWorldline p q x0) → HardLinear (cellWorldline p q (x0 + 1)) ∨ HardLinear (fun t => cellWorldline p q (x0 + 1) t || cellWorldline p q (x0 + 2) t)) ∧
      (HardSublinear (cellWorldline p q x0) → HardSublinear (cellWorldline p q (x0 + 1)) ∨ HardSublinear (fun t => cellWorldline p q (x0 + 1) t || cellWorldline p q (x0 + 2) t)) ∧
      (HardRobust (cellWorldline p q x0) → HardRobust (cellWorldline p q (x0 + 1)) ∨ HardRobust (fun t => cellWorldline p q (x0 + 1) t || cellWorldline p q (x0 + 2) t))) ∧
    (∀ k : Nat,
      (HardLinear (cellWorldline p q x0) → ∃ j : Nat, k ≤ j ∧ j ≤ k + 1 ∧ HardLinear (cellWorldline p q (x0 + (j : Int)))) ∧
      (HardSublinear (cellWorldline p q x0) → ∃ j : Nat, k ≤ j ∧ j ≤ k + 1 ∧ HardSublinear (cellWorldline p q (x0 + (j : Int)))) ∧
      (HardRobust (cellWorldline p q x0) → ∃ j : Nat, k ≤ j ∧ j ≤ k + 1 ∧ HardRobust (cellWorldline p q (x0 + (j : Int))))) := by
  obtain ⟨s1, s2, s3⟩ := ray_hard_step p q hq hlo hhi x0
  obtain ⟨c1, c2, c3⟩ := ray_unroll_core p q hq hlo hhi x0
  have hno_neg : 0 ≤ p → ¬ ∃ t, rayPos p q x0 (t + 1) - rayPos p q x0 t = -1 := fun hp0 ⟨t, ht⟩ => by
    rcases (subluminal_ray_shift_and_anchor_window p q hq hlo hhi x0).2.2.1 hp0 t with h0 | h1 <;> omega
  have hbond : 0 ≤ p →
      (HardLinear (cellWorldline p q x0) → HardLinear (cellWorldline p q (x0 + 1)) ∨ HardLinear (rayNeighborOr p q x0)) ∧
      (HardSublinear (cellWorldline p q x0) → HardSublinear (cellWorldline p q (x0 + 1)) ∨ HardSublinear (rayNeighborOr p q x0)) ∧
      (HardRobust (cellWorldline p q x0) → HardRobust (cellWorldline p q (x0 + 1)) ∨ HardRobust (rayNeighborOr p q x0)) := fun hp0 =>
    ⟨fun h0 => Classical.byContradiction fun hn => c1 h0 (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)) (fun hex => False.elim (hno_neg hp0 hex)),
     fun h0 => Classical.byContradiction fun hn => c2 h0 (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)) (fun hex => False.elim (hno_neg hp0 hex)),
     fun h0 => Classical.byContradiction fun hn => c3 h0 (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)) (fun hex => False.elim (hno_neg hp0 hex))⟩
  refine ⟨s1, s2, s3, hbond, fun k => ?_⟩
  induction k with
  | zero => exact ⟨fun h => ⟨0, by omega, by omega, by simpa using h⟩, fun h => ⟨0, by omega, by omega, by simpa using h⟩, fun h => ⟨0, by omega, by omega, by simpa using h⟩⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, hj1, hj2, hhj⟩ := ih1 h
      rcases show j = k ∨ j = k + 1 by omega with hjk | hjk
      · rw [hjk] at hhj; rcases (ray_hard_step p q hq hlo hhi (x0 + (k : Int))).1 hhj with h1 | h2
        · exact ⟨k + 1, by omega, by omega, by rw [show x0 + ((k + 1 : Nat) : Int) = x0 + (k : Int) + 1 by omega]; exact h1⟩
        · exact ⟨k + 2, by omega, by omega, by rw [show x0 + ((k + 2 : Nat) : Int) = x0 + (k : Int) + 2 by omega]; exact h2⟩
      · rw [hjk] at hhj; exact ⟨k + 1, by omega, by omega, hhj⟩
    · obtain ⟨j, hj1, hj2, hhj⟩ := ih2 h
      rcases show j = k ∨ j = k + 1 by omega with hjk | hjk
      · rw [hjk] at hhj; rcases (ray_hard_step p q hq hlo hhi (x0 + (k : Int))).2.1 hhj with h1 | h2
        · exact ⟨k + 1, by omega, by omega, by rw [show x0 + ((k + 1 : Nat) : Int) = x0 + (k : Int) + 1 by omega]; exact h1⟩
        · exact ⟨k + 2, by omega, by omega, by rw [show x0 + ((k + 2 : Nat) : Int) = x0 + (k : Int) + 2 by omega]; exact h2⟩
      · rw [hjk] at hhj; exact ⟨k + 1, by omega, by omega, hhj⟩
    · obtain ⟨j, hj1, hj2, hhj⟩ := ih3 h
      rcases show j = k ∨ j = k + 1 by omega with hjk | hjk
      · rw [hjk] at hhj; rcases (ray_hard_step p q hq hlo hhi (x0 + (k : Int))).2.2 hhj with h1 | h2
        · exact ⟨k + 1, by omega, by omega, by rw [show x0 + ((k + 1 : Nat) : Int) = x0 + (k : Int) + 1 by omega]; exact h1⟩
        · exact ⟨k + 2, by omega, by omega, by rw [show x0 + ((k + 2 : Nat) : Int) = x0 + (k : Int) + 2 by omega]; exact h2⟩
      · rw [hjk] at hhj; exact ⟨k + 1, by omega, by omega, hhj⟩

/-! ### 4. Negative Columns and Negative-Offset Rays Pass Hardness to Offsets `0` and `1` -/

/-- One-way hardness implications from `cellW · 0` and any negative column `cell · (-k)` (`k >= 1`)
to `center` or `cell · 1`, and from any ray of slope `p/q` (`-q < p < q`) at offset `-k` (`k >= 1`)
to offset `0` or offset `1`. -/
theorem west_column_hard_imp_center_or_one :
    ((HardLinear (fun n => cellW n 0) → HardLinear center ∨ HardLinear (fun n => cell n 1)) ∧
     (HardSublinear (fun n => cellW n 0) → HardSublinear center ∨ HardSublinear (fun n => cell n 1)) ∧
     (HardRobust (fun n => cellW n 0) → HardRobust center ∨ HardRobust (fun n => cell n 1))) ∧
    (∀ k : Nat, 1 ≤ k →
      (HardLinear (fun n => cell n (-(k : Int))) → HardLinear center ∨ HardLinear (fun n => cell n 1)) ∧
      (HardSublinear (fun n => cell n (-(k : Int))) → HardSublinear center ∨ HardSublinear (fun n => cell n 1)) ∧
      (HardRobust (fun n => cell n (-(k : Int))) → HardRobust center ∨ HardRobust (fun n => cell n 1))) ∧
    (∀ (p : Int) (q : Nat), 0 < q → -(q : Int) < p → p < (q : Int) → ∀ k : Nat, 1 ≤ k →
      (HardLinear (cellWorldline p q (-(k : Int))) → HardLinear (cellWorldline p q 0) ∨ HardLinear (cellWorldline p q 1)) ∧
      (HardSublinear (cellWorldline p q (-(k : Int))) → HardSublinear (cellWorldline p q 0) ∨ HardSublinear (cellWorldline p q 1)) ∧
      (HardRobust (cellWorldline p q (-(k : Int))) → HardRobust (cellWorldline p q 0) ∨ HardRobust (cellWorldline p q 1))) := by
  have hray_neg : ∀ (p : Int) (q : Nat), 0 < q → -(q : Int) < p → p < (q : Int) → ∀ k : Nat, 1 ≤ k →
      (HardLinear (cellWorldline p q (-(k : Int))) → HardLinear (cellWorldline p q 0) ∨ HardLinear (cellWorldline p q 1)) ∧
      (HardSublinear (cellWorldline p q (-(k : Int))) → HardSublinear (cellWorldline p q 0) ∨ HardSublinear (cellWorldline p q 1)) ∧
      (HardRobust (cellWorldline p q (-(k : Int))) → HardRobust (cellWorldline p q 0) ∨ HardRobust (cellWorldline p q 1)) := by
    intro p q hq hlo hhi k hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases show k = 1 ∨ 2 ≤ k by omega with rfl | hk2
      · obtain ⟨e1, e2, e3, _, _⟩ := ray_hard_imp_east_neighbor p q hq hlo hhi (-1)
        have h0 : cellWorldline p q ((-1 : Int) + 1) = cellWorldline p q 0 := by congr 1
        have h1 : cellWorldline p q ((-1 : Int) + 2) = cellWorldline p q 1 := by congr 1
        rw [h0, h1] at e1 e2 e3; exact ⟨e1, e2, e3⟩
      · obtain ⟨e1, e2, e3, _, _⟩ := ray_hard_imp_east_neighbor p q hq hlo hhi (-(k : Int))
        have h1 : cellWorldline p q (-(k : Int) + 1) = cellWorldline p q (-(((k - 1 : Nat) : Int))) := by congr 1; omega
        have h2 : cellWorldline p q (-(k : Int) + 2) = cellWorldline p q (-(((k - 2 : Nat) : Int))) := by congr 1; omega
        rw [h1, h2] at e1 e2 e3
        obtain ⟨a1, a2, a3⟩ := ih (k - 1) (by omega) (by omega)
        rcases show k = 2 ∨ 3 ≤ k by omega with rfl | hk3
        · have h0 : cellWorldline p q (-(((2 - 2 : Nat) : Int))) = cellWorldline p q 0 := by congr 1
          rw [h0] at e1 e2 e3
          exact ⟨fun h => (e1 h).elim a1 Or.inl,
                 fun h => (e2 h).elim a2 Or.inl,
                 fun h => (e3 h).elim a3 Or.inl⟩
        · obtain ⟨b1, b2, b3⟩ := ih (k - 2) (by omega) (by omega)
          exact ⟨fun h => (e1 h).elim a1 b1,
                 fun h => (e2 h).elim a2 b2,
                 fun h => (e3 h).elim a3 b3⟩
  have hcol_eq : ∀ x : Int, cellWorldline 0 1 x = fun n => cell n x :=
    fun x => funext fun n => by simp [cellWorldline, rayPos]
  have hcol_neg : ∀ k : Nat, 1 ≤ k →
      (HardLinear (fun n => cell n (-(k : Int))) → HardLinear center ∨ HardLinear (fun n => cell n 1)) ∧
      (HardSublinear (fun n => cell n (-(k : Int))) → HardSublinear center ∨ HardSublinear (fun n => cell n 1)) ∧
      (HardRobust (fun n => cell n (-(k : Int))) → HardRobust center ∨ HardRobust (fun n => cell n 1)) := by
    intro k hk
    have hr := hray_neg 0 1 (by decide) (by decide) (by decide) k hk
    have hcen : (fun n => cell n 0) = center := rfl
    rw [hcol_eq (-(k : Int)), hcol_eq 0, hcol_eq 1, hcen] at hr
    exact hr
  obtain ⟨w1, _, w2, _, w3, _⟩ := problem3_hierarchy_implies_blackCountParity_and_seed_equivalences.2.2
  obtain ⟨c1, c2, c3⟩ := hcol_neg 1 (Nat.le_refl 1)
  have hm1 : (fun n : Nat => cell n (-((1 : Nat) : Int))) = (fun n : Nat => cell n (-1)) := rfl
  rw [hm1] at c1 c2 c3
  exact ⟨⟨fun h => c1 (w1.1 h), fun h => c2 (w2.1 h), fun h => c3 (w3.1 h)⟩, hcol_neg, hray_neg⟩

/-! ### 5. Dyadic-Shell Time and Right-Span Lower Bounds for Adjacent Rays (`|p| < q`) -/

private theorem not_both_evPer_two_pow_pair {f g : Nat → Bool} (h : ¬ (EventuallyPeriodic f ∧ EventuallyPeriodic g)) (k : Nat) :
    ¬ Rule30LeftReset.EvPer f (2 ^ k) ∨ ¬ Rule30LeftReset.EvPer g (2 ^ k) := by
  apply Classical.byContradiction; intro hnot
  have hf : Rule30LeftReset.EvPer f (2 ^ k) := Classical.byContradiction fun h1 => hnot (Or.inl h1)
  have hg : Rule30LeftReset.EvPer g (2 ^ k) := Classical.byContradiction fun h2 => hnot (Or.inr h2)
  obtain ⟨Tf, hTf⟩ := hf; obtain ⟨Tg, hTg⟩ := hg
  exact h ⟨⟨Tf, 2 ^ k, Nat.two_pow_pos k, hTf⟩, ⟨Tg, 2 ^ k, Nat.two_pow_pos k, hTg⟩⟩

private theorem dyadic_pair_lower_bound {f g : Nat → Bool} {Mf Mg : Machine} {Tf Tg : Nat → Nat}
    (hf : Computes Mf f Tf) (hg : Computes Mg g Tg) (h : ¬ (EventuallyPeriodic f ∧ EventuallyPeriodic g)) (k : Nat) :
    (∃ r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧ (k + 1 ≤ Tf r ∨ k + 1 ≤ Tg r)) ∧
    (∃ r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧ (k + 1 ≤ RightSpan Mf r (Tf r) ∨ k + 1 ≤ RightSpan Mg r (Tg r))) := by
  rcases not_both_evPer_two_pow_pair h k with hnf | hng
  · obtain ⟨r1, hr1a, hr1b, hr1c⟩ := cw_time_ge hf hnf
    obtain ⟨r2, hr2a, hr2b, hr2c⟩ := cw_rightSpan_ge hf hnf
    exact ⟨⟨r1, hr1a, hr1b, Or.inl hr1c⟩, ⟨r2, hr2a, hr2b, Or.inl hr2c⟩⟩
  · obtain ⟨r1, hr1a, hr1b, hr1c⟩ := cw_time_ge hg hng
    obtain ⟨r2, hr2a, hr2b, hr2c⟩ := cw_rightSpan_ge hg hng
    exact ⟨⟨r1, hr1a, hr1b, Or.inr hr1c⟩, ⟨r2, hr2a, hr2b, Or.inr hr2c⟩⟩

/-- Dyadic-shell time and `RightSpan` lower bounds `>= k + 1` on `[2^(k-1), 2^(k-1) + 2^k)` for
every `k : Nat` and any pair of machines computing adjacent rays of slope `p/q` (`-q < p < q`)
from an initial row with a leftmost black cell (and for offset `x0` paired with
`(!r0_x0) && r0_x1` when `0 <= p < q`). -/
theorem adjacent_rays_dyadic_lower_bound (r0 : Int → Bool) (ell : Int)
    (hlb : HasLeftmostBlack r0 ell) (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) :
    (∀ {M0 M1 : Machine} {T0 T1 : Nat → Nat},
      Computes M0 (worldline r0 p q x0) T0 → Computes M1 (worldline r0 p q (x0 + 1)) T1 → ∀ k : Nat,
        (∃ r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧ (k + 1 ≤ T0 r ∨ k + 1 ≤ T1 r)) ∧
        (∃ r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧
          (k + 1 ≤ RightSpan M0 r (T0 r) ∨ k + 1 ≤ RightSpan M1 r (T1 r)))) ∧
    (0 ≤ p → ∀ {M0 Mm : Machine} {T0 Tm : Nat → Nat},
      Computes M0 (worldline r0 p q x0) T0 →
      Computes Mm (fun t => (!worldline r0 p q x0 t) && worldline r0 p q (x0 + 1) t) Tm → ∀ k : Nat,
        (∃ r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧ (k + 1 ≤ T0 r ∨ k + 1 ≤ Tm r)) ∧
        (∃ r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧
          (k + 1 ≤ RightSpan M0 r (T0 r) ∨ k + 1 ≤ RightSpan Mm r (Tm r)))) := by
  obtain ⟨hpair, hmask⟩ := subluminal_adjacent_worldlines_not_both_periodic r0 ell hlb p q hq hlo hhi x0
  exact ⟨fun h0 h1 k => dyadic_pair_lower_bound h0 h1 hpair k,
         fun hp0 {M0 Mm T0 Tm} h0 hm k => dyadic_pair_lower_bound h0 hm (hmask hp0) k⟩

/-! ### 6. Machine Time Bounds Along Rays of Slope `p/q` by Slope Regime -/

private theorem evPer_of_evConst {f : Nat → Bool} {T : Nat} {b : Bool} (h : ∀ t, T ≤ t → f t = b) :
    EventuallyPeriodic f := ⟨T, 1, Nat.succ_pos 0, fun t ht => (h (t + 1) (by omega)).trans (h t ht).symm⟩

private theorem exists_bitLen_machine_of_evPer {f : Nat → Bool} (h : EventuallyPeriodic f) :
    ∃ M : Machine, Computes M f (fun n => Rule30Problem3Bounds.bitLen n + 1) := by
  obtain ⟨T₀, P, hP, hper⟩ := h
  exact ⟨lsbPeriodicMachine f T₀ P, computes_lsbPeriodicMachine hP hper⟩

private theorem exists_const_machine_of_evConst {f : Nat → Bool} {T : Nat} {b : Bool} (h : ∀ t, T ≤ t → f t = b) :
    ∃ (M : Machine) (B : Nat), Computes M f (fun _ => B) := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, T ≤ 2 ^ k := ⟨T, self_le_two_pow T⟩
  refine ⟨dyadicMachine f k, k + 1, computes_dyadicMachine fun t ht => ?_⟩
  rw [h (t + 2 ^ k) (by omega), h t (by omega)]

/-- Machine bounds for rays of rational slope `p/q` (`q > 0`) and integer offset `x0`:
`O(1)` steps when `p < -q` or `q < p`, `(-x0).toNat + 1` steps when `p = q`, and
`bitLen n + 1` steps when `p = -q` or `p = q` (hence none of `p <= -q` or `q <= p` is
`HardLinear`, `HardSublinear`, or `HardRobust`), together with the dyadic-shell lower bound
for adjacent rays when `-q < p < q`. -/
theorem ray_machine_bounds_by_slope (q : Nat) (hq : 0 < q) :
    (∀ (p x0 : Int), (p < -(q : Int) ∨ (q : Int) < p) →
      ∃ (M : Machine) (B : Nat), Computes M (cellWorldline p q x0) (fun _ => B)) ∧
    (∀ x0 : Int,
      ∃ M : Machine, Computes M (cellWorldline (q : Int) q x0) (fun _ => (-x0).toNat + 1)) ∧
    (∀ (p x0 : Int), (p = -(q : Int) ∨ p = (q : Int)) →
      ∃ M : Machine, Computes M (cellWorldline p q x0) (fun n => Rule30Problem3Bounds.bitLen n + 1)) ∧
    (∀ (p x0 : Int), (p ≤ -(q : Int) ∨ (q : Int) ≤ p) →
      ¬ HardLinear (cellWorldline p q x0) ∧ ¬ HardSublinear (cellWorldline p q x0) ∧ ¬ HardRobust (cellWorldline p q x0)) ∧
    (∀ (p x0 : Int), -(q : Int) < p → p < (q : Int) →
      ∀ {M0 M1 : Machine} {T0 T1 : Nat → Nat},
        Computes M0 (cellWorldline p q x0) T0 → Computes M1 (cellWorldline p q (x0 + 1)) T1 → ∀ k : Nat,
          (∃ r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧ (k + 1 ≤ T0 r ∨ k + 1 ≤ T1 r)) ∧
          (∃ r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧
            (k + 1 ≤ RightSpan M0 r (T0 r) ∨ k + 1 ≤ RightSpan M1 r (T1 r)))) := by
  obtain ⟨houter, _, _⟩ := superluminal_worldline_extinction_and_velocity_trichotomy q hq
  have hout_comp : ∀ (p x0 : Int), (p < -(q : Int) ∨ (q : Int) < p) →
      ∃ (M : Machine) (B : Nat), Computes M (cellWorldline p q x0) (fun _ => B) := fun p x0 h => by
    obtain ⟨T, hT⟩ := houter p x0 h
    exact exists_const_machine_of_evConst hT
  have hdiag_ep : ∀ (p x0 : Int), (p = -(q : Int) ∨ p = (q : Int)) → EventuallyPeriodic (cellWorldline p q x0) := by
    intro p x0 hp
    rcases hp with rfl | rfl
    · have hray : ∀ t : Nat, rayPos (-(q : Int)) q x0 t = x0 - (t : Int) := fun t => by
        dsimp only [rayPos]
        have hq' : (q : Int) ≠ 0 := by omega
        rw [Int.neg_mul, ← Int.mul_neg, Int.mul_ediv_cancel_left _ hq']; omega
      by_cases hx : x0 < 0
      · refine evPer_of_evConst (T := 0) (b := false) fun t _ => ?_
        dsimp only [cellWorldline]; rw [hray t]
        exact (cell_eq_false_of_lt t (x0 - t) (by omega))
      · let j : Nat := x0.toNat
        obtain ⟨T₀, hT₀⟩ := D_periodic j
        have heq : cellWorldline (-(q : Int)) q x0 = D j := funext fun t => by
          dsimp only [cellWorldline, D]; rw [hray t]; congr 1; omega
        rw [heq]; exact ⟨T₀, 2 ^ j, Nat.two_pow_pos j, hT₀⟩
    · have hray : ∀ t : Nat, rayPos (q : Int) q x0 t = x0 + (t : Int) := fun t => by
        dsimp only [rayPos]
        have hq' : (q : Int) ≠ 0 := by omega
        rw [Int.mul_ediv_cancel_left _ hq']
      by_cases hx : 0 < x0
      · refine evPer_of_evConst (T := 0) (b := false) fun t _ => ?_
        dsimp only [cellWorldline]; rw [hray t]
        exact cell_eq_false_of_gt t (x0 + t) (by omega)
      · let j : Nat := (-x0).toNat
        have heq : cellWorldline (q : Int) q x0 = R j := funext fun t => by
          dsimp only [cellWorldline, R]; rw [hray t]; congr 1; omega
        rw [heq]; exact ⟨0, 2 ^ j, Nat.two_pow_pos j, fun t _ => R_periodic j t⟩
  have hdiag_comp : ∀ (p x0 : Int), (p = -(q : Int) ∨ p = (q : Int)) →
      ∃ M : Machine, Computes M (cellWorldline p q x0) (fun n => Rule30Problem3Bounds.bitLen n + 1) :=
    fun p x0 hp => exists_bitLen_machine_of_evPer (hdiag_ep p x0 hp)
  have hnot_hard : ∀ (p x0 : Int), (p ≤ -(q : Int) ∨ (q : Int) ≤ p) →
      ¬ HardLinear (cellWorldline p q x0) ∧ ¬ HardSublinear (cellWorldline p q x0) ∧ ¬ HardRobust (cellWorldline p q x0) := by
    intro p x0 hp
    rcases hp with hle | hge
    · rcases Int.lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨M, B, hM⟩ := hout_comp p x0 (Or.inl hlt); exact not_hard_of_const_bound hM
      · obtain ⟨M, hM⟩ := hdiag_comp p x0 (Or.inl heq); exact not_hard_of_bitLen_bound (A := 1) (B := 1) (by simpa using hM)
    · rcases Int.lt_or_eq_of_le hge with hlt | heq
      · obtain ⟨M, B, hM⟩ := hout_comp p x0 (Or.inr hlt); exact not_hard_of_const_bound hM
      · obtain ⟨M, hM⟩ := hdiag_comp p x0 (Or.inr heq.symm); exact not_hard_of_bitLen_bound (A := 1) (B := 1) (by simpa using hM)
  have hinner_bounds : ∀ (p x0 : Int), -(q : Int) < p → p < (q : Int) →
      ∀ {M0 M1 : Machine} {T0 T1 : Nat → Nat},
        Computes M0 (cellWorldline p q x0) T0 → Computes M1 (cellWorldline p q (x0 + 1)) T1 → ∀ k : Nat,
          (∃ r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧ (k + 1 ≤ T0 r ∨ k + 1 ≤ T1 r)) ∧
          (∃ r : Nat, 2 ^ (k - 1) ≤ r ∧ r < 2 ^ (k - 1) + 2 ^ k ∧
            (k + 1 ≤ RightSpan M0 r (T0 r) ∨ k + 1 ≤ RightSpan M1 r (T1 r))) := by
    intro p x0 hlo hhi M0 M1 T0 T1 h0 h1 k
    have hlb : HasLeftmostBlack singleSeedRow 0 := ⟨rfl, fun x hx => decide_eq_false (by omega)⟩
    have hcell_eq : ∀ y : Int, cellWorldline p q y = worldline singleSeedRow p q y := fun y => funext fun t => by
      dsimp only [cellWorldline, worldline]
      have : ∀ (s : Nat) (z : Int), evol singleSeedRow s z = cell s z := by
        intro s; induction s with
        | zero => intro z; rfl
        | succ s ih => intro z; dsimp only [evol, cell]; rw [ih (z - 1), ih z, ih (z + 1)]
      exact (this t (rayPos p q y t)).symm
    rw [hcell_eq x0] at h0; rw [hcell_eq (x0 + 1)] at h1
    exact (adjacent_rays_dyadic_lower_bound singleSeedRow 0 hlb p q hq hlo hhi x0).1 h0 h1 k
  have heast_const : ∀ x0 : Int, ∃ M : Machine, Computes M (cellWorldline (q : Int) q x0) (fun _ => (-x0).toNat + 1) := fun x0 => by
    have hray : ∀ t : Nat, rayPos (q : Int) q x0 t = x0 + (t : Int) := fun t => by
      dsimp only [rayPos]
      have hq' : (q : Int) ≠ 0 := by omega
      rw [Int.mul_ediv_cancel_left _ hq']
    refine ⟨dyadicMachine (cellWorldline (q : Int) q x0) (-x0).toNat, computes_dyadicMachine fun t _ => ?_⟩
    by_cases hx : 0 < x0
    · dsimp only [cellWorldline]; rw [hray (t + 2 ^ (-x0).toNat), hray t]
      have h1 := cell_eq_false_of_gt (t + 2 ^ (-x0).toNat) (x0 + (((t + 2 ^ (-x0).toNat : Nat) : Int))) (by omega)
      have h2 := cell_eq_false_of_gt t (x0 + (t : Int)) (by omega)
      rw [h1, h2]
    · let j : Nat := (-x0).toNat
      have heq : ∀ s : Nat, cellWorldline (q : Int) q x0 s = R j s := fun s => by
        dsimp only [cellWorldline, R]; rw [hray s]; congr 1; omega
      change cellWorldline (q : Int) q x0 (t + 2 ^ j) = cellWorldline (q : Int) q x0 t
      rw [heq (t + 2 ^ j), heq t]; exact R_periodic j t
  exact ⟨hout_comp, heast_const, hdiag_comp, hnot_hard, hinner_bounds⟩

end Ruliology.CellularAutomata.Rule30SubluminalRayComplexity
