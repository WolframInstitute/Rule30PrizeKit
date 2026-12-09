module

public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# In-place binary-to-radix-`b` short-division compilers and all-base automaticity exclusions under Rule 30 Problem 3

Constructs a 3-symbol (`s = 0`) in-place binary-to-radix-`b` Euclidean short-division compiler on
the kit's `Rule30Problem3.Machine` for every radix `b >= 2`, proves MSB-first endomorphism-monoid
reversal and all-radix finite-`b`-kernel equivalence, and shows that `Problem3` (as well as
`Problem3Verbal` and `Problem3Robust`) excludes `b`-automaticity and finite `b`-kernels for
`Rule30Prize.center` in every individual base `b >= 2`:

## Headlines

1. `in_place_binary_short_division_radix_compiler`: for every radix `b >= 2` and every base-`b`
   LSB DFAO `A : RadixAutomaton b`, `radixMachine hb A` uses zero extra work symbols (`s = 0`)
   and computes `A.eval hb` within `(2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1` steps.
2. `msb_radix_automaton_reversal_and_quadratic_log_compiler`: compiles every MSB-first base-`b`
   DFAO `M : MSBRadixAutomaton b` (`b >= 2`) via endomorphism-monoid packing into an exact LSB
   `RadixAutomaton b` and hence into a `O((log n)^2)` 3-symbol binary `Machine`.
3. `finite_radix_kernel_characterization_for_all_bases`: proves that `IsRadixAutomatic b hb f`,
   `HasFiniteRadixKernel b hb f`, and finite list coverage of all base-`b` slices
   `{n |-> f (b^k * n + r) | r < b^k}` are equivalent for every radix `b >= 2`.
4. `problem3_hierarchy_excludes_all_radix_automatic_and_kernels`: under `Problem3Robust` (and
   hence under `Problem3Verbal` and official `Problem3`), for every individual base `b >= 2`,
   `center` is neither LSB-`b`-automatic, nor MSB-`b`-automatic, nor of finite base-`b` kernel.
5. `ternary_aperiodic_cantor_witness_and_model_separation`: certifies the odd-radix (`b = 3`)
   discrete Cantor middle-thirds sequence `cantorTernaryUr` as aperiodic yet `3`-automatic and
   computable in `(2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1` steps on the binary one-tape model.

## How the proofs work

- **3-symbol in-place binary short division.** On `Rule30Problem3.Machine`, the input tape holds
  `n` in base `2`, not base `b`. Because `2 * r + beta <= 2 * (b - 1) + 1 < 2 * b` for every
  remainder `0 <= r < b` and binary bit `beta in {0, 1}`, each Euclidean quotient digit
  `(2 * r + beta) / b` lies in `{0, 1}` and overwrites the existing binary cell in place without
  expanding the 3-symbol alphabet (`0 = blank`, `1 = bit 0`, `2 = bit 1`). Keeping leading zero
  quotient bits encoded as `1` preserves the fixed active span `[0, bitLenUr n)` across all
  passes, while a 1-bit `nz` flag detects `x / b = 0` at cell `-1` after at most `bitLenUr n`
  passes of `2 * bitLenUr n + 2` steps.
- **MSB-first reversal via endomorphism composition.** Reading MSB digits `d_{k-1} ... d_0` from
  `M.init` applies `(tau_{d_0} o ... o tau_{d_{k-1}}) M.init` where `tau_d q = M.step q d`.
  Packing maps `Fin Q -> Fin Q` as base-`Q` integers in `Fin (Q^Q)` lets the LSB division stream
  compose `F |-> F o tau_d` on the fly with zero tape reversal.
- **Junk-pruned base-`b` kernel coalgebras.** Forwarding `RadixAutomaton b` pairs each state with
  its value at `0` (`Fin (2 * Q)`) so `b * 0 + 0 = 0` holds without trailing-zero hypotheses;
  conversely, replacing non-slice elements of a finite covering list `f :: S` with `f` yields a
  closed `Fin (S.length + 1)` decimation coalgebra.

## Relation to the kit and scope

- Formalizes the base-`b` (`b >= 2`) and dual-digit-order invariance noted informally in
  `Rule30Problem3.lean`'s module header (`L025`), extending the base-`2` LSB compilers of
  `Rule30PrizeHierarchy` (`TwoAutomaton`) and `Rule30TwoKernelCartier` (`LSBAutomaton`,
  `HasFiniteCartierClosure`) to arbitrary radices `b >= 2` and both LSB and MSB digit orders.
- Whereas `Problem1` via Cobham's theorem (`equivalents/Cobham.lean`) rules out `center` being
  *simultaneously* `2`- and `3`-automatic, `Problem3` (and `Problem3Robust`) rules out
  `b`-automaticity in **every single base `b >= 2` individually**. `Problem1` and `Problem3`
  themselves remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30UniversalRadixAutomaticity
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3

/-! ### 1. Structurally Fueled Binary & Radix-`b` Primitives and General Base-`b` LSB DFAOs -/

def bitLenAuxUr : Nat -> Nat -> Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, x + 1 => 1 + bitLenAuxUr fuel ((x + 1) / 2)

def bitLenUr (n : Nat) : Nat := bitLenAuxUr n n

private theorem bitLenAuxUr_eq : forall (f1 f2 x : Nat), x ≤ f1 -> x ≤ f2 -> bitLenAuxUr f1 x = bitLenAuxUr f2 x
  | 0, f2, x, h1, _ => by
    have hx0 : x = 0 := by omega
    subst hx0; cases f2 <;> rfl
  | _ + 1, 0, x, _, h2 => by
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | _ + 1, _ + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, x + 1, h1, h2 => by
    dsimp only [bitLenAuxUr]
    rw [bitLenAuxUr_eq f1 f2 ((x + 1) / 2) (by omega) (by omega)]

private theorem bitLenUr_step (m : Nat) : bitLenUr (m + 1) = 1 + bitLenUr ((m + 1) / 2) := by
  unfold bitLenUr
  change 1 + bitLenAuxUr m ((m + 1) / 2) = 1 + bitLenAuxUr ((m + 1) / 2) ((m + 1) / 2)
  rw [bitLenAuxUr_eq m ((m + 1) / 2) ((m + 1) / 2) (by omega) (Nat.le_refl _)]

def radixLenAuxUr (b : Nat) : Nat -> Nat -> Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, x + 1 => 1 + radixLenAuxUr b fuel ((x + 1) / b)

def radixLenUr (b : Nat) (_hb : 2 ≤ b) (n : Nat) : Nat := radixLenAuxUr b n n

private theorem radixLenAuxUr_eq (b : Nat) (hb : 2 ≤ b) :
    forall (f1 f2 x : Nat), x ≤ f1 -> x ≤ f2 -> radixLenAuxUr b f1 x = radixLenAuxUr b f2 x
  | 0, f2, x, h1, _ => by
    have hx0 : x = 0 := by omega
    subst hx0; cases f2 <;> rfl
  | _ + 1, 0, x, _, h2 => by
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | _ + 1, _ + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, x + 1, h1, h2 => by
    dsimp only [radixLenAuxUr]
    have hdiv : (x + 1) / b ≤ x := by have := Nat.div_lt_self (show 0 < x + 1 by omega) (by omega : 1 < b); omega
    rw [radixLenAuxUr_eq b hb f1 f2 ((x + 1) / b) (by omega) (by omega)]

private theorem radixLenUr_step (b : Nat) (hb : 2 ≤ b) (m : Nat) :
    radixLenUr b hb (m + 1) = 1 + radixLenUr b hb ((m + 1) / b) := by
  unfold radixLenUr
  have hdiv : (m + 1) / b ≤ m := by have := Nat.div_lt_self (show 0 < m + 1 by omega) (by omega : 1 < b); omega
  change 1 + radixLenAuxUr b m ((m + 1) / b) = 1 + radixLenAuxUr b ((m + 1) / b) ((m + 1) / b)
  rw [radixLenAuxUr_eq b hb m ((m + 1) / b) ((m + 1) / b) hdiv (Nat.le_refl _)]

private theorem bitLenUr_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ bitLenUr n := by
  rcases n with _ | m
  · omega
  · rw [bitLenUr_step]; omega

private theorem lt_two_pow_bitLenUr : forall n : Nat, n < 2 ^ bitLenUr n := by
  intro n; induction n using Nat.strongRecOn with
  | ind x ih =>
    rcases x with _ | m
    · decide
    · rw [bitLenUr_step]
      have hsub := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
      rw [Nat.add_comm 1 _, Nat.pow_succ]; omega

private theorem two_pow_pred_bitLenUr_le : forall n : Nat, 1 ≤ n -> 2 ^ (bitLenUr n - 1) ≤ n := by
  intro n; induction n using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    by_cases hx1 : x = 1
    · subst hx1; decide
    · rcases x with _ | m
      · omega
      · rw [bitLenUr_step]
        have hdiv_pos : 1 ≤ (m + 1) / 2 := by omega
        have hsub := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide)) hdiv_pos
        have hbl_pos : 1 ≤ bitLenUr ((m + 1) / 2) := bitLenUr_pos hdiv_pos
        have hexp : 1 + bitLenUr ((m + 1) / 2) - 1 = (bitLenUr ((m + 1) / 2) - 1) + 1 := by omega
        rw [hexp, Nat.pow_succ]; omega

private theorem radixLenUr_le_bitLenUr (b : Nat) (hb : 2 ≤ b) : forall n : Nat, radixLenUr b hb n ≤ bitLenUr n := by
  have hmono : forall u v : Nat, u ≤ v -> bitLenUr u ≤ bitLenUr v := by
    intro u; induction u using Nat.strongRecOn with
    | ind a iha =>
      intro v hav
      rcases a with _ | a'
      · exact Nat.zero_le _
      · rcases v with _ | v'
        · omega
        · rw [bitLenUr_step, bitLenUr_step]
          have hdv : (a' + 1) / 2 ≤ (v' + 1) / 2 := Nat.div_le_div_right hav
          have := iha ((a' + 1) / 2) (Nat.div_lt_self (Nat.succ_pos a') (by decide)) ((v' + 1) / 2) hdv
          omega
  intro n; induction n using Nat.strongRecOn with
  | ind x ih =>
    rcases x with _ | m
    · exact Nat.zero_le _
    · rw [radixLenUr_step b hb, bitLenUr_step]
      have h1 : (m + 1) / b ≤ (m + 1) / 2 := Nat.div_le_div_left hb (by decide)
      have hsub := ih ((m + 1) / b) (Nat.div_lt_self (Nat.succ_pos m) (by omega))
      have hm2 := hmono ((m + 1) / b) ((m + 1) / 2) h1
      omega

structure RadixAutomaton (b : Nat) where
  q : Nat
  init : Fin (q + 1)
  step : Fin (q + 1) -> Fin b -> Fin (q + 1)
  out : Fin (q + 1) -> Bool

def RadixAutomaton.evalAux {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b) :
    Nat -> Fin (A.q + 1) -> Nat -> Bool
  | 0, st, _ => A.out st
  | _ + 1, st, 0 => A.out st
  | fuel + 1, st, x + 1 =>
    A.evalAux hb fuel (A.step st ⟨(x + 1) % b, Nat.mod_lt (x + 1) (by omega)⟩) ((x + 1) / b)

def RadixAutomaton.evalFrom {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    (st : Fin (A.q + 1)) (n : Nat) : Bool :=
  A.evalAux hb n st n

def RadixAutomaton.eval {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b) (n : Nat) : Bool :=
  A.evalFrom hb A.init n

def IsRadixAutomatic (b : Nat) (hb : 2 ≤ b) (f : Nat -> Bool) : Prop :=
  exists A : RadixAutomaton b, forall n : Nat, A.eval hb n = f n

private theorem evalAux_eq_ur {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b) :
    forall (f1 f2 : Nat) (st : Fin (A.q + 1)) (x : Nat), x ≤ f1 -> x ≤ f2 ->
      A.evalAux hb f1 st x = A.evalAux hb f2 st x
  | 0, f2, st, x, h1, _ => by
    have hx0 : x = 0 := by omega
    subst hx0; cases f2 <;> rfl
  | _ + 1, 0, st, x, _, h2 => by
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | _ + 1, _ + 1, _, 0, _, _ => rfl
  | f1 + 1, f2 + 1, st, x + 1, h1, h2 => by
    dsimp only [RadixAutomaton.evalAux]
    have hdiv : (x + 1) / b ≤ x := by have := Nat.div_lt_self (show 0 < x + 1 by omega) (by omega : 1 < b); omega
    exact evalAux_eq_ur hb A f1 f2 _ ((x + 1) / b) (by omega) (by omega)

private theorem evalFrom_pos_ur {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    (st : Fin (A.q + 1)) {x : Nat} (hx : 1 ≤ x) :
    A.evalFrom hb st x = A.evalFrom hb (A.step st ⟨x % b, Nat.mod_lt x (by omega)⟩) (x / b) := by
  rcases x with _ | m
  · omega
  · unfold RadixAutomaton.evalFrom
    have hdiv : (m + 1) / b ≤ m := by have := Nat.div_lt_self (show 0 < m + 1 by omega) (by omega : 1 < b); omega
    change A.evalAux hb m (A.step st ⟨(m + 1) % b, _⟩) ((m + 1) / b) = _
    exact evalAux_eq_ur hb A m ((m + 1) / b) _ ((m + 1) / b) hdiv (Nat.le_refl _)

/-! ### 2. 3-Symbol In-Place Binary-to-Radix-`b` Short-Division Turing Machine (Headline 1) -/

inductive DivCtrlUr (Q b : Nat)
  | start0
  | scanR (st : Fin Q)
  | divL (st : Fin Q) (rem : Fin b) (nz : Bool)

def encCtrlUr {Q b : Nat} : DivCtrlUr Q b -> Fin (Q + 2 * b * Q + 1)
  | .start0 => ⟨0, by omega⟩
  | .scanR st => ⟨1 + st.val, by omega⟩
  | .divL st rem nz =>
    ⟨1 + Q + (st.val * (2 * b) + (2 * rem.val + (if nz then 1 else 0))), by
      have h1 : st.val + 1 ≤ Q := st.isLt
      have h2 : (st.val + 1) * (2 * b) ≤ Q * (2 * b) := Nat.mul_le_mul_right (2 * b) h1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm Q (2 * b)] at h2
      cases nz <;> simp <;> omega⟩

def decCtrlUr {Q b : Nat} (_hQ : 0 < Q) (hb : 2 ≤ b) (p : Fin (Q + 2 * b * Q + 1)) : DivCtrlUr Q b :=
  if _hp0 : p.val = 0 then .start0
  else if hp1 : p.val < 1 + Q then .scanR ⟨p.val - 1, by omega⟩
  else
    let k := p.val - (1 + Q)
    have hk_lt : k < Q * (2 * b) := by dsimp only [k]; rw [Nat.mul_comm Q (2 * b)]; omega
    have hst_lt : k / (2 * b) < Q := by
      refine Classical.byContradiction fun hge => ?_
      have hmul : Q * (2 * b) ≤ (k / (2 * b)) * (2 * b) := Nat.mul_le_mul_right (2 * b) (by omega)
      have hdiv : (k / (2 * b)) * (2 * b) ≤ k := Nat.div_mul_le_self k (2 * b)
      omega
    let r2 := k % (2 * b)
    have hr2_lt : r2 < 2 * b := Nat.mod_lt k (by omega)
    .divL ⟨k / (2 * b), hst_lt⟩ ⟨r2 / 2, by omega⟩ (decide (r2 % 2 = 1))

private theorem decCtrlUr_encCtrlUr {Q b : Nat} (hQ : 0 < Q) (hb : 2 ≤ b) (c : DivCtrlUr Q b) :
    decCtrlUr hQ hb (encCtrlUr c) = c := by
  cases c with
  | start0 => unfold decCtrlUr encCtrlUr; simp
  | scanR st =>
    unfold decCtrlUr encCtrlUr; dsimp only
    have hne : 1 + st.val ≠ 0 := by omega
    have hlt : 1 + st.val < 1 + Q := by omega
    simp only [hne, hlt, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  | divL st rem nz =>
    unfold decCtrlUr encCtrlUr; dsimp only
    have hne0 : 1 + Q + (st.val * (2 * b) + (2 * rem.val + if nz = true then 1 else 0)) ≠ 0 := by omega
    have hnot1 : ¬ (1 + Q + (st.val * (2 * b) + (2 * rem.val + if nz = true then 1 else 0)) < 1 + Q) := by omega
    simp only [hne0, hnot1, ↓reduceDIte]
    let low : Nat := 2 * rem.val + (if nz = true then 1 else 0)
    have hlow_lt : low < 2 * b := by dsimp only [low]; cases nz <;> simp <;> omega
    have hsub : 1 + Q + (st.val * (2 * b) + low) - (1 + Q) = low + st.val * (2 * b) := by omega
    have hdiv : (low + st.val * (2 * b)) / (2 * b) = st.val := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
    have hmod : (low + st.val * (2 * b)) % (2 * b) = low := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow_lt]
    have hrem : low / 2 = rem.val := by dsimp only [low]; cases nz <;> simp <;> omega
    have hnz : decide (low % 2 = 1) = nz := by dsimp only [low]; cases nz <;> simp <;> omega
    congr 1
    · apply Fin.ext; dsimp only; dsimp only [low] at hsub hdiv; rw [hsub, hdiv]
    · apply Fin.ext; dsimp only; dsimp only [low] at hsub hmod hrem; rw [hsub, hmod, hrem]
    · dsimp only [low] at hsub hmod hnz; rw [hsub, hmod, hnz]

def radixMachine {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b) : Machine where
  q := (A.q + 1) + 2 * b * (A.q + 1)
  s := 0
  δ := fun p sym =>
    match decCtrlUr (Nat.succ_pos A.q) hb p with
    | .start0 =>
      if sym.val == 0 then .inl (A.out A.init)
      else .inr (encCtrlUr (.scanR A.init), sym, .right)
    | .scanR st =>
      if sym.val == 0 then .inr (encCtrlUr (.divL st ⟨0, by omega⟩ false), sym, .left)
      else .inr (encCtrlUr (.scanR st), sym, .right)
    | .divL st rem nz =>
      if sym.val == 0 then
        let st' := A.step st rem
        if nz then .inr (encCtrlUr (.scanR st'), sym, .right)
        else .inl (A.out st')
      else
        let val := 2 * rem.val + (if sym.val == 2 then 1 else 0)
        let qBit := decide (b ≤ val)
        let rem' : Fin b := ⟨val % b, Nat.mod_lt val (by omega)⟩
        let qSym : Fin 3 := if qBit then ⟨2, by decide⟩ else ⟨1, by decide⟩
        .inr (encCtrlUr (.divL st rem' (nz || qBit)), qSym, .left)

private def symOfBitUr {s : Nat} (u : Nat) : Fin (s + 3) :=
  if u % 2 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩

private theorem symOfBitUr_ne_zero {s : Nat} (u : Nat) : (symOfBitUr (s := s) u).val ≠ 0 := by
  unfold symOfBitUr
  by_cases ho : u % 2 = 1
  · rw [ite_eq_left ho]; dsimp only; omega
  · rw [ite_eq_right ho]; dsimp only; omega

private def TapeHoldsUr {s : Nat} (L x : Nat) (tape : Int -> Fin (s + 3)) : Prop :=
  (forall i : Int, (i < 0 ∨ (L : Int) ≤ i) -> tape i = ⟨0, by omega⟩) ∧
  (forall m : Nat, m < L -> tape (m : Int) = symOfBitUr (x / 2 ^ m))

private def DivSweepTapeUr {s : Nat} (L k x Q : Nat) (tape : Int -> Fin (s + 3)) : Prop :=
  (forall i : Int, (i < 0 ∨ (L : Int) ≤ i) -> tape i = ⟨0, by omega⟩) ∧
  (forall m : Nat, k ≤ m -> m < L -> tape (m : Int) = symOfBitUr (Q / 2 ^ (m - k))) ∧
  (forall m : Nat, m < k -> tape (m : Int) = symOfBitUr (x / 2 ^ m))

private theorem testBit_eq_div_mod_ur : forall (u x : Nat), x.testBit u = decide ((x / 2 ^ u) % 2 = 1)
  | 0, x => by rw [Nat.pow_zero, Nat.div_one, Nat.testBit_zero]
  | u + 1, x => by rw [Nat.testBit_succ, testBit_eq_div_mod_ur u (x / 2), Nat.pow_succ, Nat.mul_comm (2 ^ u) 2, ← Nat.div_div_eq_div_mul]

private theorem init_tapeHoldsUr (M : Machine) {n : Nat} (hn : 1 ≤ n) :
    TapeHoldsUr (bitLenUr n) n (M.init n).tape := by
  let L := bitLenUr n
  have hL_pos : 1 ≤ L := bitLenUr_pos hn
  have hpow_le : 2 ^ (L - 1) ≤ n := two_pow_pred_bitLenUr_le n hn
  have hlt_pow : n < 2 ^ L := lt_two_pow_bitLenUr n
  refine ⟨fun i hout => ?_, fun m hm => ?_⟩
  · dsimp only [Machine.init]
    have hnc : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := by
      rintro ⟨_, h2⟩
      rcases hout with hneg | hge
      · omega
      · have hm_ge : L ≤ i.toNat := by omega
        have hp : 2 ^ L ≤ 2 ^ i.toNat := Nat.pow_le_pow_right (by decide) hm_ge
        omega
    rw [ite_eq_right hnc]
  · dsimp only [Machine.init, symOfBitUr]
    have hm_le : 2 ^ m ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hc : (0 : Int) ≤ (m : Int) ∧ 2 ^ (m : Int).toNat ≤ n := ⟨by omega, by simpa using Nat.le_trans hm_le hpow_le⟩
    rw [ite_eq_left hc]
    have hto : (m : Int).toNat = m := Int.toNat_natCast m
    rw [hto, testBit_eq_div_mod_ur m n]
    by_cases hodd : (n / 2 ^ m) % 2 = 1 <;> simp [hodd]

private theorem div_mod_lt_two_mul_ur {val b : Nat} (_hb : 0 < b) (hlt : val < 2 * b) :
    val = b * (if b ≤ val then 1 else 0) + val % b := by
  by_cases hge : b ≤ val
  · rw [ite_eq_left hge]
    let u := val - b
    have hu_lt : u < b := by dsimp only [u]; omega
    have hval : val = u + 1 * b := by dsimp only [u]; omega
    have hmod : val % b = u := by rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
    rw [hmod]; dsimp only [u]; omega
  · rw [ite_eq_right hge, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

private theorem run_step_inr_ur {M : Machine} {n t : Nat} {c c' : Cfg M}
    (hr : M.run n t = .inr c) (hs : c.step = .inr c') : M.run n (t + 1) = .inr c' := by
  dsimp only [Machine.run]; rw [hr]; exact hs

private theorem run_step_inl_ur {M : Machine} {n t : Nat} {c : Cfg M} {ans : Bool}
    (hr : M.run n t = .inr c) (hs : c.step = .inl ans) : M.run n (t + 1) = .inl ans := by
  dsimp only [Machine.run]; rw [hr]; exact hs

private def stCtrlUr {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    (c : DivCtrlUr (A.q + 1) b) : Fin ((radixMachine hb A).q + 1) :=
  encCtrlUr c

private theorem radixMachine_delta_start0 {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    (sym : Fin ((radixMachine hb A).s + 3)) :
    (radixMachine hb A).δ (stCtrlUr hb A .start0) sym =
      (if sym.val == 0 then .inl (A.out A.init)
       else .inr (stCtrlUr hb A (.scanR A.init), sym, .right)) := by
  unfold radixMachine stCtrlUr; dsimp only
  rw [decCtrlUr_encCtrlUr (Nat.succ_pos A.q) hb]

private theorem radixMachine_delta_scanR {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    (st : Fin (A.q + 1)) (sym : Fin ((radixMachine hb A).s + 3)) :
    (radixMachine hb A).δ (stCtrlUr hb A (.scanR st)) sym =
      (if sym.val == 0 then .inr (stCtrlUr hb A (.divL st ⟨0, by omega⟩ false), sym, .left)
       else .inr (stCtrlUr hb A (.scanR st), sym, .right)) := by
  unfold radixMachine stCtrlUr; dsimp only
  rw [decCtrlUr_encCtrlUr (Nat.succ_pos A.q) hb]

private theorem radixMachine_delta_divL_blank {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    (st : Fin (A.q + 1)) (rem : Fin b) (nz : Bool) :
    (radixMachine hb A).δ (stCtrlUr hb A (.divL st rem nz)) ⟨0, by omega⟩ =
      (if nz then .inr (stCtrlUr hb A (.scanR (A.step st rem)), ⟨0, by omega⟩, .right)
       else .inl (A.out (A.step st rem))) := by
  unfold radixMachine stCtrlUr; dsimp only
  rw [decCtrlUr_encCtrlUr (Nat.succ_pos A.q) hb]; rfl

private theorem radixMachine_delta_divL_digit {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    (st : Fin (A.q + 1)) (rem : Fin b) (nz : Bool) (u : Nat) :
    (radixMachine hb A).δ (stCtrlUr hb A (.divL st rem nz)) (symOfBitUr u) =
      .inr (stCtrlUr hb A (.divL st ⟨(2 * rem.val + u % 2) % b, Nat.mod_lt _ (by omega)⟩
              (nz || decide (b ≤ 2 * rem.val + u % 2))),
            (if decide (b ≤ 2 * rem.val + u % 2) then ⟨2, by omega⟩ else ⟨1, by omega⟩),
            .left) := by
  unfold radixMachine stCtrlUr symOfBitUr; dsimp only
  rw [decCtrlUr_encCtrlUr (Nat.succ_pos A.q) hb]
  by_cases ho : u % 2 = 1
  · rw [ite_eq_left ho, ho]; simp
  · have h0 : u % 2 = 0 := by omega
    rw [ite_eq_right ho, h0]; simp

private theorem scanR_walk_ur {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    {n L x : Nat} (st : Fin (A.q + 1)) :
    forall (d t : Nat) (c : Cfg (radixMachine hb A)),
      d ≤ L ->
      (radixMachine hb A).run n t = .inr c ->
      c.state = stCtrlUr hb A (.scanR st) ->
      c.head = ((L - d : Nat) : Int) ->
      TapeHoldsUr L x c.tape ->
      exists c' : Cfg (radixMachine hb A),
        (radixMachine hb A).run n (t + d + 1) = .inr c' ∧
        c'.state = stCtrlUr hb A (.divL st ⟨0, by omega⟩ false) ∧
        c'.head = (L : Int) - 1 ∧
        c'.tape = c.tape
  | 0, t, c, _, hr, hst, hhd, htp => by
    rw [Nat.sub_zero] at hhd
    rw [Nat.add_zero]
    have hblank : c.tape c.head = ⟨0, by omega⟩ := by rw [hhd]; exact htp.1 (L : Int) (Or.inr (Int.le_refl _))
    have hcs : c.step = .inr ⟨stCtrlUr hb A (.divL st ⟨0, by omega⟩ false), (L : Int) - 1, c.tape⟩ := by
      unfold Cfg.step; rw [hst, hblank, radixMachine_delta_scanR]; simp only [beq_self_eq_true, ↓reduceIte]
      congr 1; congr 1
      · dsimp only [Move.apply]; rw [hhd]
      · funext i; by_cases hi : i = c.head
        · rw [ite_eq_left hi, hi, ← hblank]
        · rw [ite_eq_right hi]
    exact ⟨_, run_step_inr_ur hr hcs, rfl, rfl, rfl⟩
  | d' + 1, t, c, hdL, hr, hst, hhd, htp => by
    let j : Nat := L - (d' + 1)
    have hj_lt : j < L := by dsimp only [j]; omega
    have hdig : c.tape c.head = symOfBitUr (x / 2 ^ j) := by rw [hhd]; exact htp.2 j hj_lt
    have hbeq0 : ((symOfBitUr (s := (radixMachine hb A).s) (x / 2 ^ j)).val == 0) = false :=
      beq_false_of_ne (symOfBitUr_ne_zero _)
    have hcs : c.step = .inr ⟨stCtrlUr hb A (.scanR st), ((L - d' : Nat) : Int), c.tape⟩ := by
      unfold Cfg.step; rw [hst, hdig, radixMachine_delta_scanR, hbeq0]; simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1; congr 1
      · dsimp only [Move.apply]; rw [hhd]; omega
      · funext i; by_cases hi : i = c.head
        · rw [ite_eq_left hi, hi, ← hdig]
        · rw [ite_eq_right hi]
    have hr1 := run_step_inr_ur hr hcs
    obtain ⟨c', hrun', hst', hhd', htp'⟩ := scanR_walk_ur hb A st d' (t + 1) _ (by omega) hr1 rfl rfl htp
    rw [show t + 1 + d' + 1 = t + (d' + 1) + 1 by omega] at hrun'
    exact ⟨c', hrun', hst', hhd', htp'⟩

private theorem divL_walk_ur {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    {n L x : Nat} (st : Fin (A.q + 1)) :
    forall (k t : Nat) (c : Cfg (radixMachine hb A)),
      k ≤ L ->
      (radixMachine hb A).run n t = .inr c ->
      c.state = stCtrlUr hb A (.divL st ⟨(x / 2 ^ k) % b, Nat.mod_lt _ (by omega)⟩ (decide (0 < (x / 2 ^ k) / b))) ->
      c.head = (k : Int) - 1 ->
      DivSweepTapeUr L k x ((x / 2 ^ k) / b) c.tape ->
      exists c' : Cfg (radixMachine hb A),
        (radixMachine hb A).run n (t + k) = .inr c' ∧
        c'.state = stCtrlUr hb A (.divL st ⟨x % b, Nat.mod_lt _ (by omega)⟩ (decide (0 < x / b))) ∧
        c'.head = -1 ∧
        TapeHoldsUr L (x / b) c'.tape
  | 0, t, c, _, hr, hst, hhd, hsw => by
    have hst0 : c.state = stCtrlUr hb A (.divL st ⟨x % b, Nat.mod_lt _ (by omega)⟩ (decide (0 < x / b))) := by
      simpa using hst
    rw [Nat.add_zero]
    refine ⟨c, hr, hst0, by omega, ⟨hsw.1, fun m hm => ?_⟩⟩
    have h0 := hsw.2.1 m (Nat.zero_le m) hm
    simpa using h0
  | k' + 1, t, c, hkL, hr, hst, hhd, hsw => by
    have hk_lt : k' < L := by omega
    have hhd_eq : c.head = (k' : Int) := by omega
    have hdig : c.tape c.head = symOfBitUr (x / 2 ^ k') := by
      rw [hhd_eq]; exact hsw.2.2 k' (Nat.lt_succ_self k')
    let hi := x / 2 ^ (k' + 1)
    let hi_new := x / 2 ^ k'
    let Q := hi / b
    let r := hi % b
    let beta := hi_new % 2
    have hhorner : hi_new = 2 * hi + beta := by
      dsimp only [hi, hi_new, beta]
      have h1 : x / 2 ^ (k' + 1) = (x / 2 ^ k') / 2 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      rw [h1]; omega
    let val := 2 * r + beta
    have hr_lt : r < b := Nat.mod_lt hi (by omega)
    have hval_lt : val < 2 * b := by dsimp only [val, beta]; omega
    let qBit : Bool := decide (b ≤ val)
    let qNat : Nat := if b ≤ val then 1 else 0
    have hval_split : 2 * r + beta = b * qNat + val % b := div_mod_lt_two_mul_ur (by omega) hval_lt
    have hhi_eq : hi_new = (val % b) + (2 * Q + qNat) * b := by
      have hdivm : b * Q + r = hi := Nat.div_add_mod hi b
      have hexp : (2 * Q + qNat) * b = 2 * (b * Q) + b * qNat := by
        rw [Nat.add_mul, Nat.mul_comm (2 * Q) b, Nat.mul_comm qNat b, ← Nat.mul_assoc b 2 Q, Nat.mul_comm b 2, Nat.mul_assoc]
      rw [hexp]; omega
    have hvmod_lt : val % b < b := Nat.mod_lt val (by omega)
    have hQ_new : hi_new / b = 2 * Q + qNat := by
      rw [hhi_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hvmod_lt, Nat.zero_add]
    have hr_new : hi_new % b = val % b := by
      rw [hhi_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvmod_lt]
    have hnz_new : (decide (0 < Q) || qBit) = decide (0 < hi_new / b) := by
      rw [hQ_new]; dsimp only [qBit, qNat]
      by_cases hbv : b ≤ val
      · simp [hbv]
      · simp [hbv]
    let qSym : Fin ((radixMachine hb A).s + 3) := if qBit then ⟨2, by omega⟩ else ⟨1, by omega⟩
    let tape' : Int -> Fin ((radixMachine hb A).s + 3) := fun i => if i = c.head then qSym else c.tape i
    have hcs : c.step = .inr ⟨stCtrlUr hb A (.divL st ⟨hi_new % b, Nat.mod_lt _ (by omega)⟩ (decide (0 < hi_new / b))), (k' : Int) - 1, tape'⟩ := by
      unfold Cfg.step; rw [hst, hdig, radixMachine_delta_divL_digit]; dsimp only [Move.apply]
      have hrem_fin : (⟨(2 * r + beta) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = ⟨hi_new % b, Nat.mod_lt _ (by omega)⟩ := Fin.ext hr_new.symm
      have hhd_sub : c.head - 1 = (k' : Int) - 1 := by rw [hhd_eq]
      change Sum.inr (⟨stCtrlUr hb A (.divL st ⟨(2 * r + beta) % b, Nat.mod_lt _ (by omega)⟩ (decide (0 < Q) || qBit)), c.head - 1, tape'⟩ : Cfg (radixMachine hb A)) = _
      rw [hrem_fin, hnz_new, hhd_sub]
    have hsw' : DivSweepTapeUr L k' x (hi_new / b) tape' := by
      refine ⟨fun i hout => ?_, fun m hmk hmL => ?_, fun m hmk => ?_⟩
      · dsimp only [tape']
        have hne_i : i ≠ c.head := by rw [hhd_eq]; rcases hout with h1 | h2 <;> omega
        rw [ite_eq_right hne_i]; exact hsw.1 i hout
      · dsimp only [tape']; rw [hQ_new]
        by_cases hmeq : m = k'
        · subst hmeq
          rw [ite_eq_left hhd_eq.symm, Nat.sub_self, Nat.pow_zero, Nat.div_one]
          dsimp only [qSym, qBit, qNat, symOfBitUr]
          by_cases hbv : b ≤ val <;> simp [hbv] <;> omega
        · have hne_m : (m : Int) ≠ c.head := by rw [hhd_eq]; omega
          rw [ite_eq_right hne_m]
          have hold := hsw.2.1 m (by omega) hmL
          have hexp : m - k' = (m - (k' + 1)) + 1 := by omega
          have hsh : (2 * Q + qNat) / 2 ^ (m - k') = Q / 2 ^ (m - (k' + 1)) := by
            rw [hexp, Nat.pow_succ, Nat.mul_comm (2 ^ (m - (k' + 1))) 2, ← Nat.div_div_eq_div_mul]
            have hq2 : (2 * Q + qNat) / 2 = Q := by dsimp only [qNat]; by_cases hbv : b ≤ val <;> simp [hbv] <;> omega
            rw [hq2]
          rw [hsh]; exact hold
      · dsimp only [tape']
        have hne_m2 : (m : Int) ≠ c.head := by rw [hhd_eq]; omega
        rw [ite_eq_right hne_m2]; exact hsw.2.2 m (by omega)
    have hr1 := run_step_inr_ur hr hcs
    obtain ⟨c', hrun', hst', hhd', htp'⟩ := divL_walk_ur hb A st k' (t + 1) _ (by omega) hr1 rfl rfl hsw'
    rw [show t + 1 + k' = t + (k' + 1) by omega] at hrun'
    exact ⟨c', hrun', hst', hhd', htp'⟩

private theorem division_loop_ur {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b) {n L : Nat} (_hL : 1 ≤ L) :
    forall (x : Nat), 1 ≤ x -> x < 2 ^ L ->
      forall (t : Nat) (d : Nat) (st : Fin (A.q + 1)) (c : Cfg (radixMachine hb A)),
        d ≤ L ->
        (radixMachine hb A).run n t = .inr c ->
        c.state = stCtrlUr hb A (.scanR st) ->
        c.head = ((L - d : Nat) : Int) ->
        TapeHoldsUr L x c.tape ->
        exists T_end : Nat,
          T_end ≤ t + (2 * L + 2) * radixLenUr b hb x ∧
          (radixMachine hb A).run n T_end = .inl (A.evalFrom hb st x) :=
  fun x => Nat.strongRecOn x fun y ih hy1 hy_lt t d st c hdL hr hst hhd htp => by
    obtain ⟨c1, hr1, hst1, hhd1, htp1⟩ := scanR_walk_ur hb A (x := y) st d t c hdL hr hst hhd htp
    have hdiv0 : y / 2 ^ L = 0 := Nat.div_eq_of_lt hy_lt
    have hst1' : c1.state = stCtrlUr hb A (.divL st ⟨(y / 2 ^ L) % b, Nat.mod_lt _ (by omega)⟩ (decide (0 < (y / 2 ^ L) / b))) := by
      rw [hst1]; congr 1; congr 1 <;> simp [hdiv0]
    have hsw1 : DivSweepTapeUr L L y ((y / 2 ^ L) / b) c1.tape := by
      rw [htp1]; exact ⟨htp.1, fun m h1 h2 => by omega, htp.2⟩
    obtain ⟨c2, hr2, hst2, hhd2, htp2⟩ := divL_walk_ur hb A (x := y) st L (t + d + 1) c1 (Nat.le_refl L) hr1 hst1' hhd1 hsw1
    have hblank_m1 : c2.tape c2.head = ⟨0, by omega⟩ := by rw [hhd2]; exact htp2.1 (-1) (Or.inl (by omega))
    let st' := A.step st ⟨y % b, Nat.mod_lt y (by omega)⟩
    have hev_step : A.evalFrom hb st y = A.evalFrom hb st' (y / b) := evalFrom_pos_ur hb A st hy1
    have hrl_step : radixLenUr b hb y = 1 + radixLenUr b hb (y / b) := by
      rcases y with _ | ym
      · omega
      · exact radixLenUr_step b hb ym
    by_cases hquot : 0 < y / b
    · have hdec_true : decide (0 < y / b) = true := decide_eq_true hquot
      have hcs2 : c2.step = .inr ⟨stCtrlUr hb A (.scanR st'), 0, c2.tape⟩ := by
        unfold Cfg.step; rw [hst2, hblank_m1, radixMachine_delta_divL_blank, hdec_true]; simp only [↓reduceIte]
        congr 1; congr 1
        · dsimp only [Move.apply]; rw [hhd2]; omega
        · funext i; by_cases hi : i = c2.head
          · rw [ite_eq_left hi, hi, ← hblank_m1]
          · rw [ite_eq_right hi]
      have hr3 := run_step_inr_ur hr2 hcs2
      have hyb_lt : y / b < y := Nat.div_lt_self (by omega) (by omega)
      have hyb_pow : y / b < 2 ^ L := Nat.lt_trans hyb_lt hy_lt
      obtain ⟨T_end, hT_le, hT_run⟩ := ih (y / b) hyb_lt hquot hyb_pow
        (t + d + 1 + L + 1) L st' _ (Nat.le_refl L) hr3 rfl (by rw [Nat.sub_self]; rfl) htp2
      rw [← hev_step] at hT_run
      refine ⟨T_end, ?_, hT_run⟩
      rw [hrl_step, Nat.mul_add, Nat.mul_one]
      generalize (2 * L + 2) * radixLenUr b hb (y / b) = remSteps at hT_le ⊢
      omega
    · have hyb0 : y / b = 0 := Nat.eq_zero_of_not_pos hquot
      have hdec_false : decide (0 < y / b) = false := decide_eq_false hquot
      have hcs2 : c2.step = .inl (A.out st') := by
        unfold Cfg.step; rw [hst2, hblank_m1, radixMachine_delta_divL_blank, hdec_false]; rfl
      have hr3 := run_step_inl_ur hr2 hcs2
      have hout_eq : A.out st' = A.evalFrom hb st y := by
        rw [hev_step, hyb0]; rfl
      rw [hout_eq] at hr3
      refine ⟨t + d + 1 + L + 1, ?_, hr3⟩
      rw [hrl_step, hyb0]; dsimp only [radixLenUr, radixLenAuxUr]; omega

/-- In-place 3-symbol binary-to-radix-`b` short-division compiler: for every radix `b >= 2` and
every base-`b` LSB DFAO `A : RadixAutomaton b`, the 3-symbol (`s = 0`) one-tape machine
`radixMachine hb A` computes `A.eval hb` within `(2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1`
steps (`in_place_binary_short_division_radix_compiler`). -/
theorem in_place_binary_short_division_radix_compiler {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b) :
    (radixMachine hb A).s = 0 ∧
    Computes (radixMachine hb A) (A.eval hb) (fun n => (2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1) := by
  refine ⟨rfl, fun n => ?_⟩
  let M := radixMachine hb A
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : M.run 0 1 = .inl (A.eval hb 0) := by
      change (M.init 0).step = .inl (A.out A.init)
      unfold Cfg.step
      have hst0 : (M.init 0).state = stCtrlUr hb A .start0 := rfl
      have htp0 : (M.init 0).tape 0 = ⟨0, by omega⟩ := by dsimp only [Machine.init]; simp
      have hhd0 : (M.init 0).head = 0 := rfl
      rw [hst0, hhd0, htp0, radixMachine_delta_start0]; rfl
    dsimp only
    have hT0 : (2 * bitLenUr 0 + 2) * (bitLenUr 0 + 1) + 1 = 1 + 2 := rfl
    rw [hT0]; exact Machine.run_add h1 2
  · have hn1 : 1 ≤ n := by omega
    let L := bitLenUr n
    have hL1 : 1 ≤ L := bitLenUr_pos hn1
    have hth : TapeHoldsUr L n (M.init n).tape := init_tapeHoldsUr M hn1
    have hdig0 : (M.init n).tape 0 = symOfBitUr (n / 2 ^ 0) := hth.2 0 (by omega)
    have hbeq0 : ((symOfBitUr (s := M.s) (n / 2 ^ 0)).val == 0) = false :=
      beq_false_of_ne (symOfBitUr_ne_zero _)
    have hstep0 : M.run n 1 = .inr ⟨stCtrlUr hb A (.scanR A.init), 1, (M.init n).tape⟩ := by
      change (M.init n).step = _
      unfold Cfg.step
      have hst0 : (M.init n).state = stCtrlUr hb A .start0 := rfl
      have hhd0 : (M.init n).head = 0 := rfl
      rw [hst0, hhd0, hdig0, radixMachine_delta_start0, hbeq0]; simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1; congr 1
      · funext i; by_cases hi : i = 0
        · rw [ite_eq_left hi, hi, ← hdig0]
        · rw [ite_eq_right hi]
    obtain ⟨T_end, hT_le, hT_run⟩ := division_loop_ur hb A hL1 n hn1 (lt_two_pow_bitLenUr n)
      1 (L - 1) A.init _ (by omega) hstep0 rfl (by dsimp only; omega) hth
    have hrl_le : radixLenUr b hb n ≤ L := radixLenUr_le_bitLenUr b hb n
    have hmul_le : (2 * L + 2) * radixLenUr b hb n ≤ (2 * L + 2) * (L + 1) :=
      Nat.mul_le_mul_left (2 * L + 2) (by omega)
    have htot_le : T_end ≤ (2 * L + 2) * (L + 1) + 1 := by omega
    have hadd := Machine.run_add hT_run (((2 * L + 2) * (L + 1) + 1) - T_end)
    rwa [Nat.add_sub_cancel' htot_le] at hadd

/-! ### 3. MSB-First Base-`b` DFAOs & Endomorphism-Monoid Reversal Compiler (Headline 2) -/

structure MSBRadixAutomaton (b : Nat) where
  q : Nat
  init : Fin (q + 1)
  step : Fin (q + 1) -> Fin b -> Fin (q + 1)
  out : Fin (q + 1) -> Bool

def msbDigitsAuxUr (b : Nat) (hb : 2 ≤ b) : Nat -> Nat -> List (Fin b)
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, x + 1 => msbDigitsAuxUr b hb fuel ((x + 1) / b) ++ [⟨(x + 1) % b, Nat.mod_lt (x + 1) (by omega)⟩]

def msbDigitsUr (b : Nat) (hb : 2 ≤ b) (n : Nat) : List (Fin b) := msbDigitsAuxUr b hb n n

private theorem msbDigitsAuxUr_eq (b : Nat) (hb : 2 ≤ b) :
    forall (f1 f2 x : Nat), x ≤ f1 -> x ≤ f2 -> msbDigitsAuxUr b hb f1 x = msbDigitsAuxUr b hb f2 x
  | 0, f2, x, h1, _ => by
    have hx0 : x = 0 := by omega
    subst hx0; cases f2 <;> rfl
  | _ + 1, 0, x, _, h2 => by
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | _ + 1, _ + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, x + 1, h1, h2 => by
    dsimp only [msbDigitsAuxUr]
    have hdiv : (x + 1) / b ≤ x := by have := Nat.div_lt_self (show 0 < x + 1 by omega) (by omega : 1 < b); omega
    rw [msbDigitsAuxUr_eq b hb f1 f2 ((x + 1) / b) (by omega) (by omega)]

private theorem msbDigitsUr_step (b : Nat) (hb : 2 ≤ b) (m : Nat) :
    msbDigitsUr b hb (m + 1) = msbDigitsUr b hb ((m + 1) / b) ++ [⟨(m + 1) % b, Nat.mod_lt (m + 1) (by omega)⟩] := by
  unfold msbDigitsUr
  have hdiv : (m + 1) / b ≤ m := by have := Nat.div_lt_self (show 0 < m + 1 by omega) (by omega : 1 < b); omega
  change msbDigitsAuxUr b hb m ((m + 1) / b) ++ _ = msbDigitsAuxUr b hb ((m + 1) / b) ((m + 1) / b) ++ _
  rw [msbDigitsAuxUr_eq b hb m ((m + 1) / b) ((m + 1) / b) hdiv (Nat.le_refl _)]

def MSBRadixAutomaton.eval {b : Nat} (hb : 2 ≤ b) (M : MSBRadixAutomaton b) (n : Nat) : Bool :=
  M.out ((msbDigitsUr b hb n).foldl M.step M.init)

def IsMSBRadixAutomatic (b : Nat) (hb : 2 ≤ b) (f : Nat -> Bool) : Prop :=
  exists M : MSBRadixAutomaton b, forall n : Nat, M.eval hb n = f n

def encEndoAuxUr (Q : Nat) (F : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => encEndoAuxUr Q F k + F k * (Q ^ k)

private theorem encEndoAuxUr_lt (Q : Nat) (F : Nat -> Nat) :
    forall k : Nat, (forall i : Nat, i < k -> F i < Q) -> encEndoAuxUr Q F k < Q ^ k
  | 0, _ => by simp [encEndoAuxUr]
  | k + 1, hF => by
    dsimp only [encEndoAuxUr]
    have ih := encEndoAuxUr_lt Q F k (fun i hi => hF i (by omega))
    have hFk : F k + 1 ≤ Q := hF k (Nat.lt_succ_self k)
    have hmul : (F k + 1) * (Q ^ k) ≤ Q * (Q ^ k) := Nat.mul_le_mul_right (Q ^ k) hFk
    have h1 : encEndoAuxUr Q F k + F k * (Q ^ k) < Q ^ k + F k * (Q ^ k) := Nat.add_lt_add_right ih _
    have h2 : Q ^ k + F k * (Q ^ k) = (F k + 1) * (Q ^ k) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [Nat.pow_succ, Nat.mul_comm (Q ^ k) Q]
    exact Nat.lt_of_lt_of_le (by rw [← h2]; exact h1) hmul

private theorem encEndoAuxUr_digit {Q : Nat} (hQ : 0 < Q) (F : Nat -> Nat) :
    forall k : Nat, (forall j : Nat, j < k -> F j < Q) ->
      forall i : Nat, i < k -> ((encEndoAuxUr Q F k) / (Q ^ i)) % Q = F i
  | 0, _, _, hi => by omega
  | k + 1, hF, i, hi => by
    dsimp only [encEndoAuxUr]
    have hlt_k := encEndoAuxUr_lt Q F k (fun j hj => hF j (by omega))
    have hQpow : 0 < Q ^ i := Nat.pow_pos hQ
    by_cases hieq : i = k
    · subst hieq
      rw [Nat.add_mul_div_right _ _ hQpow, Nat.div_eq_of_lt hlt_k, Nat.zero_add]
      exact Nat.mod_eq_of_lt (hF i (Nat.lt_succ_self i))
    · have hi_lt : i < k := by omega
      have hk_eq : k = (k - i - 1) + 1 + i := by omega
      have hpow2 : Q ^ k = (Q ^ (k - i - 1) * Q) * (Q ^ i) := by
        calc Q ^ k = Q ^ ((k - i - 1) + 1 + i) := congrArg (Q ^ ·) hk_eq
        _ = Q ^ ((k - i - 1) + 1) * Q ^ i := Nat.pow_add Q ((k - i - 1) + 1) i
        _ = (Q ^ (k - i - 1) * Q) * Q ^ i := by rw [Nat.pow_succ]
      have hterm : F k * (Q ^ k) = ((F k * Q ^ (k - i - 1)) * Q) * (Q ^ i) := by
        rw [hpow2, ← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hterm, Nat.add_mul_div_right _ _ hQpow, Nat.add_mul_mod_self_right]
      exact encEndoAuxUr_digit hQ F k (fun j hj => hF j (by omega)) i hi_lt

def encEndoUr {Q : Nat} (hQ : 0 < Q) (F : Fin Q -> Fin Q) : Fin (((Q ^ Q - 1)) + 1) :=
  ⟨encEndoAuxUr Q (fun i => (F ⟨i % Q, Nat.mod_lt i hQ⟩).val) Q, by
    rw [Nat.sub_add_cancel (Nat.one_le_pow Q Q hQ)]
    exact encEndoAuxUr_lt Q _ Q (fun i _ => (F ⟨i % Q, Nat.mod_lt i hQ⟩).isLt)⟩

def decEndoUr {Q : Nat} (hQ : 0 < Q) (code : Fin (((Q ^ Q - 1)) + 1)) (s : Fin Q) : Fin Q :=
  ⟨(code.val / (Q ^ s.val)) % Q, Nat.mod_lt _ hQ⟩

def msbToLSBRadixAutomaton {b : Nat} (_hb : 2 ≤ b) (M : MSBRadixAutomaton b) : RadixAutomaton b :=
  let hQ : 0 < M.q + 1 := Nat.succ_pos M.q
  { q := (M.q + 1) ^ (M.q + 1) - 1
    init := encEndoUr hQ (fun s => s)
    step := fun code d => encEndoUr hQ (fun s => decEndoUr hQ code (M.step s d))
    out := fun code => M.out (decEndoUr hQ code M.init) }

/-- MSB-first to LSB-first base-`b` DFAO reversal and `O((log n)^2)` binary one-tape compilation:
for every radix `b >= 2` and every `M : MSBRadixAutomaton b`, `msbToLSBRadixAutomaton hb M`
evaluates identically to `M.eval hb` on all inputs `n : Nat`, and `radixMachine` computes
`M.eval hb` in `(2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1` steps
(`msb_radix_automaton_reversal_and_quadratic_log_compiler`). -/
theorem msb_radix_automaton_reversal_and_quadratic_log_compiler
    {b : Nat} (hb : 2 ≤ b) (M : MSBRadixAutomaton b) :
    (forall n : Nat, (msbToLSBRadixAutomaton hb M).eval hb n = M.eval hb n) ∧
    Computes (radixMachine hb (msbToLSBRadixAutomaton hb M)) (M.eval hb)
      (fun n => (2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1) := by
  let Q := M.q + 1
  have hQ : 0 < Q := Nat.succ_pos M.q
  let A := msbToLSBRadixAutomaton hb M
  have hdec_enc : forall (F : Fin Q -> Fin Q) (s : Fin Q), decEndoUr hQ (encEndoUr hQ F) s = F s := by
    intro F s; apply Fin.ext
    have hd := encEndoAuxUr_digit hQ (fun i => (F ⟨i % Q, Nat.mod_lt i hQ⟩).val) Q
      (fun j _ => (F ⟨j % Q, Nat.mod_lt j hQ⟩).isLt) s.val s.isLt
    dsimp only [decEndoUr, encEndoUr]; rw [hd]
    have hfin : (⟨s.val % Q, Nat.mod_lt s.val hQ⟩ : Fin Q) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
    rw [hfin]
  have heval_gen : forall (x : Nat) (F : Fin Q -> Fin Q),
      A.evalFrom hb (encEndoUr hQ F) x = M.out (F ((msbDigitsUr b hb x).foldl M.step M.init)) := by
    intro x; induction x using Nat.strongRecOn with
    | ind y ih =>
      intro F
      rcases y with _ | m
      · change M.out (decEndoUr hQ (encEndoUr hQ F) M.init) = M.out (F M.init)
        rw [hdec_enc]
      · rw [evalFrom_pos_ur hb A (encEndoUr hQ F) (Nat.succ_pos m), msbDigitsUr_step b hb m, List.foldl_append]
        dsimp only [List.foldl]
        let d0 : Fin b := ⟨(m + 1) % b, Nat.mod_lt (m + 1) (by omega)⟩
        have hstep_eq : A.step (encEndoUr hQ F) d0 = encEndoUr hQ (fun s => decEndoUr hQ (encEndoUr hQ F) (M.step s d0)) := rfl
        rw [hstep_eq]
        have ih_sub := ih ((m + 1) / b) (Nat.div_lt_self (Nat.succ_pos m) (by omega))
          (fun s => decEndoUr hQ (encEndoUr hQ F) (M.step s d0))
        rw [ih_sub, hdec_enc]
  have hall : forall n : Nat, A.eval hb n = M.eval hb n := fun n => heval_gen n (fun s => s)
  refine ⟨hall, fun n => ?_⟩
  rw [← hall n]
  exact (in_place_binary_short_division_radix_compiler hb A).2 n

/-! ### 4. Universal Base-`b` Finite-Kernel Characterization & All-Radix `Problem3` Exclusions (Headlines 3 & 4) -/

def HasFiniteRadixKernel (b : Nat) (_hb : 2 ≤ b) (f : Nat -> Bool) : Prop :=
  exists (m : Nat) (init : Fin (m + 1)) (G : Fin (m + 1) -> (Nat -> Bool))
    (tr : Fin (m + 1) -> Fin b -> Fin (m + 1)),
    (forall n : Nat, G init n = f n) ∧
    (forall (s : Fin (m + 1)) (d : Fin b) (n : Nat), G s (b * n + d.val) = G (tr s d) n)

def FiniteListCoversRadixSlices (b : Nat) (f : Nat -> Bool) : Prop :=
  exists S : List (Nat -> Bool),
    forall (k r : Nat), r < b ^ k -> exists g : Nat -> Bool, g ∈ S ∧ forall n : Nat, f (b ^ k * n + r) = g n

/-- Universal base-`b` Cobham-Eilenberg kernel equivalence: for every radix `b >= 2` and every
`f : Nat -> Bool`, LSB base-`b` automaticity, coalgebraic finite base-`b` kernel closure, and
finite list coverage of all base-`b` slices `n |-> f (b^k * n + r)` (`r < b^k`) are equivalent
(`finite_radix_kernel_characterization_for_all_bases`). -/
theorem finite_radix_kernel_characterization_for_all_bases
    (b : Nat) (hb : 2 ≤ b) (f : Nat -> Bool) :
    (IsRadixAutomatic b hb f ↔ HasFiniteRadixKernel b hb f) ∧
    (HasFiniteRadixKernel b hb f ↔ FiniteListCoversRadixSlices b f) := by
  have h12 : IsRadixAutomatic b hb f -> HasFiniteRadixKernel b hb f := by
    rintro ⟨A, hA⟩
    let Q := A.q + 1
    let encP (st : Fin Q) (v0 : Bool) : Fin (2 * Q) :=
      ⟨2 * st.val + (if v0 then 1 else 0), by cases v0 <;> simp <;> omega⟩
    let toFin (p : Fin (2 * Q)) : Fin ((2 * A.q + 1) + 1) := ⟨p.val, by dsimp only [Q] at p; omega⟩
    let stOf (p : Fin ((2 * A.q + 1) + 1)) : Fin Q := ⟨p.val / 2, by dsimp only [Q]; omega⟩
    let v0Of (p : Fin ((2 * A.q + 1) + 1)) : Bool := decide (p.val % 2 = 1)
    let G (p : Fin ((2 * A.q + 1) + 1)) (n : Nat) : Bool :=
      if n = 0 then v0Of p else A.evalFrom hb (stOf p) n
    let tr (p : Fin ((2 * A.q + 1) + 1)) (d : Fin b) : Fin ((2 * A.q + 1) + 1) :=
      let st' := A.step (stOf p) d
      let v0' := if d.val = 0 then v0Of p else A.out st'
      toFin (encP st' v0')
    have hst_enc : forall (st : Fin Q) (v : Bool), stOf (toFin (encP st v)) = st := by
      intro st v; apply Fin.ext; dsimp only [stOf, toFin, encP]; cases v <;> simp <;> omega
    have hv0_enc : forall (st : Fin Q) (v : Bool), v0Of (toFin (encP st v)) = v := by
      intro st v; dsimp only [v0Of, toFin, encP]; cases v <;> simp <;> omega
    refine ⟨2 * A.q + 1, toFin (encP A.init (A.out A.init)), G, tr, fun n => ?_, fun p d n => ?_⟩
    · dsimp only [G]; rw [hst_enc, hv0_enc]
      by_cases hn0 : n = 0
      · subst hn0; rw [ite_eq_left rfl, ← hA 0]; rfl
      · rw [ite_eq_right hn0, ← hA n]; rfl
    · dsimp only [G, tr]; rw [hst_enc, hv0_enc]
      by_cases hn0 : n = 0
      · subst hn0; rw [Nat.mul_zero, Nat.zero_add]
        by_cases hd0 : d.val = 0
        · simp [hd0]
        · rw [ite_eq_right hd0, ite_eq_left rfl, ite_eq_right hd0]
          have hd_pos : 1 ≤ d.val := by omega
          rw [evalFrom_pos_ur hb A (stOf p) hd_pos]
          have hmod_d : (⟨d.val % b, Nat.mod_lt d.val (by omega)⟩ : Fin b) = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
          rw [hmod_d, Nat.div_eq_of_lt d.isLt]; rfl
      · have hbn1 : 1 ≤ b * n + d.val := by
          have := Nat.mul_le_mul (show 1 ≤ b by omega) (show 1 ≤ n by omega); omega
        have hbn_pos : b * n + d.val ≠ 0 := by omega
        rw [ite_eq_right hbn_pos, ite_eq_right hn0]
        rw [evalFrom_pos_ur hb A (stOf p) hbn1]
        have hmod : (b * n + d.val) % b = d.val := by
          rw [Nat.add_comm, Nat.mul_comm b n, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt]
        have hdiv : (b * n + d.val) / b = n := by
          rw [Nat.add_comm, Nat.mul_comm b n, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt d.isLt, Nat.zero_add]
        have hfin : (⟨(b * n + d.val) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = d := Fin.ext hmod
        rw [hfin, hdiv]
  have h21 : HasFiniteRadixKernel b hb f -> IsRadixAutomatic b hb f := by
    rintro ⟨m, init, G, tr, hinit, htr⟩
    let A : RadixAutomaton b := { q := m, init := init, step := tr, out := fun s => G s 0 }
    have hev : forall (n : Nat) (s : Fin (m + 1)), A.evalFrom hb s n = G s n := by
      intro n; induction n using Nat.strongRecOn with
      | ind y ih =>
        intro s
        rcases y with _ | ym
        · rfl
        · rw [evalFrom_pos_ur hb A s (Nat.succ_pos ym)]
          have hih := ih ((ym + 1) / b) (Nat.div_lt_self (Nat.succ_pos ym) (by omega)) (tr s ⟨(ym + 1) % b, Nat.mod_lt _ (by omega)⟩)
          rw [hih, ← htr s ⟨(ym + 1) % b, Nat.mod_lt _ (by omega)⟩ ((ym + 1) / b)]
          congr 1; dsimp only; exact Nat.div_add_mod (ym + 1) b
    exact ⟨A, fun n => (hev n init).trans (hinit n)⟩
  have h23 : HasFiniteRadixKernel b hb f -> FiniteListCoversRadixSlices b f := by
    rintro ⟨m, init, G, tr, hinit, htr⟩
    let S : List (Nat -> Bool) := (List.range (m + 1)).map (fun i => G ⟨i % (m + 1), Nat.mod_lt i (Nat.succ_pos m)⟩)
    have hslice : forall (k r : Nat), r < b ^ k -> exists s : Fin (m + 1), forall n : Nat, f (b ^ k * n + r) = G s n := by
      intro k; induction k with
      | zero =>
        intro r hr; have hr0 : r = 0 := by simp at hr; omega
        subst hr0; refine ⟨init, fun n => ?_⟩; simp [hinit n]
      | succ k' ih =>
        intro r hr
        have hbk_pos : 0 < b ^ k' := Nat.pow_pos (by omega)
        have hq_lt : r / (b ^ k') < b := by
          refine Classical.byContradiction fun hge => ?_
          have hmul : b * (b ^ k') ≤ (r / (b ^ k')) * (b ^ k') := Nat.mul_le_mul_right (b ^ k') (by omega)
          have hdiv := Nat.div_mul_le_self r (b ^ k')
          rw [Nat.pow_succ, Nat.mul_comm (b ^ k') b] at hr; omega
        obtain ⟨s0, hs0⟩ := ih (r % (b ^ k')) (Nat.mod_lt r hbk_pos)
        let d : Fin b := ⟨r / (b ^ k'), hq_lt⟩
        refine ⟨tr s0 d, fun n => ?_⟩
        rw [← htr s0 d n]
        have hidx : b ^ (k' + 1) * n + r = b ^ k' * (b * n + d.val) + r % (b ^ k') := by
          have hdm := Nat.div_add_mod r (b ^ k')
          dsimp only [d]; rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add]; omega
        rw [hidx]; exact hs0 (b * n + d.val)
    refine ⟨S, fun k r hr => ?_⟩
    obtain ⟨s, hs⟩ := hslice k r hr
    refine ⟨G s, ?_, hs⟩
    have hmem : s.val ∈ List.range (m + 1) := List.mem_range.2 s.isLt
    have hfin : (⟨s.val % (m + 1), Nat.mod_lt s.val (Nat.succ_pos m)⟩ : Fin (m + 1)) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
    exact List.mem_map.2 ⟨s.val, hmem, congrArg G hfin⟩
  have h32 : FiniteListCoversRadixSlices b f -> HasFiniteRadixKernel b hb f := by
    rintro ⟨S, hcov⟩
    let L : List (Nat -> Bool) := f :: S
    let isSl (g : Nat -> Bool) : Prop := exists k r : Nat, r < b ^ k ∧ forall n : Nat, g n = f (b ^ k * n + r)
    have hf_sl : isSl f := ⟨0, 0, by rw [Nat.pow_zero]; decide, fun n => by rw [Nat.pow_zero, Nat.one_mul]; rfl⟩
    let getL (i : Fin (S.length + 1)) : Nat -> Bool := L[i.val]'(by dsimp only [L]; exact i.isLt)
    let G (i : Fin (S.length + 1)) : Nat -> Bool :=
      open Classical in if isSl (getL i) then getL i else f
    have hG_sl : forall i : Fin (S.length + 1), isSl (G i) := by
      intro i; dsimp only [G]
      by_cases hsl : isSl (getL i)
      · rw [ite_eq_left hsl]; exact hsl
      · rw [ite_eq_right hsl]; exact hf_sl
    have hstep_ex : forall (i : Fin (S.length + 1)) (d : Fin b),
        exists j : Fin (S.length + 1), forall n : Nat, G i (b * n + d.val) = G j n := by
      intro i d
      obtain ⟨k, r, hr_lt, hGi⟩ := hG_sl i
      have hr'_lt : b ^ k * d.val + r < b ^ (k + 1) := by
        have h1 : b ^ k * d.val + r < b ^ k * d.val + b ^ k := Nat.add_lt_add_left hr_lt _
        rw [← Nat.mul_succ] at h1
        rw [Nat.pow_succ]
        exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left (b ^ k) d.isLt)
      obtain ⟨g, hgS, hg_eq⟩ := hcov (k + 1) (b ^ k * d.val + r) hr'_lt
      have hgL : g ∈ L := List.mem_cons_of_mem f hgS
      obtain ⟨idx, hidx_lt, hget_eq⟩ := List.getElem_of_mem hgL
      let j : Fin (S.length + 1) := ⟨idx, by dsimp only [L] at hidx_lt; simpa using hidx_lt⟩
      have hgetj : getL j = g := hget_eq
      have hj_sl : isSl (getL j) := ⟨k + 1, b ^ k * d.val + r, hr'_lt, fun n => by rw [hgetj]; exact (hg_eq n).symm⟩
      have hGj : G j = g := by dsimp only [G]; rw [ite_eq_left hj_sl, hgetj]
      refine ⟨j, fun n => ?_⟩
      rw [hGj, hGi (b * n + d.val), ← hg_eq n]
      congr 1; rw [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    let tr (i : Fin (S.length + 1)) (d : Fin b) : Fin (S.length + 1) :=
      Classical.choose (hstep_ex i d)
    refine ⟨S.length, ⟨0, Nat.succ_pos _⟩, G, tr, fun n => ?_, fun i d n => Classical.choose_spec (hstep_ex i d) n⟩
    have h0 : getL ⟨0, Nat.succ_pos _⟩ = f := rfl
    dsimp only [G]; rw [h0, ite_eq_left hf_sl]
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩⟩

private theorem pow_four_eq_two_ur : forall k : Nat, 4 ^ k = 2 ^ (2 * k)
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, pow_four_eq_two_ur k, show 2 * (k + 1) = (2 * k) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega

private theorem mul_pow_eq_ur (a c : Nat) : forall k : Nat, (a * c) ^ k = a ^ k * c ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow_eq_ur a c k]
    rw [Nat.mul_assoc, Nat.mul_assoc]; congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (c ^ k) a, Nat.mul_assoc]

private theorem lin_le_two_pow_from_five_ur : forall m : Nat, 5 ≤ m -> 2 * m + 4 ≤ 2 ^ m := by
  intro m hm
  have haux : forall d : Nat, 2 * (5 + d) + 4 ≤ 2 ^ (5 + d) := by
    intro d; induction d with
    | zero => decide
    | succ u ih => rw [show 5 + (u + 1) = (5 + u) + 1 by omega, Nat.pow_succ]; omega
  simpa [show 5 + (m - 5) = m by omega] using haux (m - 5)

private theorem poly_le_two_pow_ur : forall k : Nat, exists M0 : Nat, forall m : Nat, M0 ≤ m -> (2 * m + 4) ^ k ≤ 2 ^ m
  | 0 => ⟨0, fun m _ => by simp; exact Nat.one_le_pow m 2 (by decide)⟩
  | k + 1 => by
    obtain ⟨Mk, hMk⟩ := poly_le_two_pow_ur k
    let B := 3 * (2 * k + 7 + Mk)
    refine ⟨B, fun m hm => ?_⟩
    let q := m / 3
    have hq_ge : 2 * k + 7 + Mk ≤ q := by dsimp only [q, B] at hm ⊢; omega
    have h1 : 4 ^ (k + 1) ≤ 2 ^ q := by rw [pow_four_eq_two_ur]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (2 * q + 4) ^ k ≤ 2 ^ q := hMk q (by omega)
    have h3 : 2 * q + 4 ≤ 2 ^ q := lin_le_two_pow_from_five_ur q (by omega)
    have hm_le : 2 * m + 4 ≤ 4 * (2 * q + 4) := by dsimp only [q]; omega
    have hp1 : (2 * m + 4) ^ (k + 1) ≤ (4 * (2 * q + 4)) ^ (k + 1) := Nat.pow_le_pow_left hm_le (k + 1)
    rw [mul_pow_eq_ur, Nat.pow_succ (2 * q + 4) k] at hp1
    have hp2 : 4 ^ (k + 1) * ((2 * q + 4) ^ k * (2 * q + 4)) ≤ 2 ^ q * (2 ^ q * 2 ^ q) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    have h3q : 2 ^ q * (2 ^ q * 2 ^ q) = 2 ^ (q + (q + q)) := by rw [← Nat.pow_add, ← Nat.pow_add]
    have hp3 : 2 ^ (q + (q + q)) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp only [q]; omega)
    omega

private theorem quad_bitLen_pow_eventually_le_ur (k : Nat) :
    exists N : Nat, forall n : Nat, N ≤ n -> ((2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1) ^ k ≤ n := by
  obtain ⟨M2k, hM2k⟩ := poly_le_two_pow_ur (2 * k)
  let m_min := M2k + 1
  refine ⟨2 ^ m_min + 1, fun n hn => ?_⟩
  have hp_min : 1 ≤ 2 ^ m_min := Nat.one_le_pow m_min 2 (by decide)
  have hn_pos : 1 ≤ n := by omega
  let L := bitLenUr n
  let m := L - 1
  have hm_ge : m_min ≤ m := by
    have hlt := lt_two_pow_bitLenUr n
    have hm_lt : m_min < L := by
      refine Classical.byContradiction fun hle => ?_
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show L ≤ m_min by omega)
      dsimp only [L] at hp; omega
    dsimp only [m]; omega
  have hL_eq : L = m + 1 := by have := bitLenUr_pos hn_pos; dsimp only [L, m]; omega
  have hquad : (2 * L + 2) * (L + 1) + 1 ≤ (2 * m + 4) ^ 2 := by
    have hlhs : 2 * L + 2 = 2 * m + 4 := by omega
    have hl1 : L + 1 = m + 2 := by omega
    rw [hlhs, hl1, Nat.pow_two]
    have hsplit : (2 * m + 4) * (2 * m + 4) = (2 * m + 4) * (m + 2) + (2 * m + 4) * (m + 2) := by
      rw [← Nat.mul_add, show (m + 2) + (m + 2) = 2 * m + 4 by omega]
    have hge1 : 1 ≤ (2 * m + 4) * (m + 2) := Nat.mul_le_mul (by omega : 1 ≤ 2 * m + 4) (by omega : 1 ≤ m + 2)
    omega
  have hp1 : ((2 * L + 2) * (L + 1) + 1) ^ k ≤ ((2 * m + 4) ^ 2) ^ k := Nat.pow_le_pow_left hquad k
  rw [← Nat.pow_mul] at hp1
  have hp2 : (2 * m + 4) ^ (2 * k) ≤ 2 ^ m := hM2k m (by dsimp only [m_min] at hm_ge; omega)
  have hp3 : 2 ^ m ≤ n := two_pow_pred_bitLenUr_le n hn_pos
  dsimp only [L] at hp1; omega

/-- All-radix automaticity and finite-kernel exclusions across the `Problem3` hierarchy: under
`Problem3Robust` (and therefore under `Problem3Verbal` and official `Problem3`), for every
individual radix `b >= 2`, `Rule30Prize.center` is neither LSB-`b`-automatic, nor
MSB-`b`-automatic, nor of finite base-`b` kernel, and no finite list `S` covers its base-`b`
slices (`problem3_hierarchy_excludes_all_radix_automatic_and_kernels`). -/
theorem problem3_hierarchy_excludes_all_radix_automatic_and_kernels :
    (Problem3Robust -> forall (b : Nat) (hb : 2 ≤ b),
      ¬ IsRadixAutomatic b hb center ∧
      ¬ IsMSBRadixAutomatic b hb center ∧
      ¬ HasFiniteRadixKernel b hb center ∧
      (forall S : List (Nat -> Bool), exists (k r : Nat), r < b ^ k ∧
        forall g : Nat -> Bool, g ∈ S -> exists n : Nat, center (b ^ k * n + r) ≠ g n)) ∧
    (Problem3Verbal -> forall (b : Nat) (hb : 2 ≤ b),
      ¬ IsRadixAutomatic b hb center ∧ ¬ IsMSBRadixAutomatic b hb center ∧ ¬ HasFiniteRadixKernel b hb center) ∧
    (Problem3 -> forall (b : Nat) (hb : 2 ≤ b),
      ¬ IsRadixAutomatic b hb center ∧ ¬ IsMSBRadixAutomatic b hb center ∧ ¬ HasFiniteRadixKernel b hb center) := by
  have hcore : Problem3Robust -> forall (b : Nat) (hb : 2 ≤ b),
      ¬ IsRadixAutomatic b hb center ∧
      ¬ IsMSBRadixAutomatic b hb center ∧
      ¬ HasFiniteRadixKernel b hb center ∧
      (forall S : List (Nat -> Bool), exists (k r : Nat), r < b ^ k ∧
        forall g : Nat -> Bool, g ∈ S -> exists n : Nat, center (b ^ k * n + r) ≠ g n) := by
    intro hP3R b hb
    have hnot_lsb : ¬ IsRadixAutomatic b hb center := by
      rintro ⟨A, hA⟩
      have hc : Computes (radixMachine hb A) center (fun n => (2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1) := fun n => by
        rw [← hA n]; exact (in_place_binary_short_division_radix_compiler hb A).2 n
      exact hP3R ⟨radixMachine hb A, _, hc, quad_bitLen_pow_eventually_le_ur⟩
    have hnot_msb : ¬ IsMSBRadixAutomatic b hb center := by
      rintro ⟨M, hM⟩
      have hc := (msb_radix_automaton_reversal_and_quadratic_log_compiler hb M).1
      exact hnot_lsb ⟨msbToLSBRadixAutomaton hb M, fun n => (hc n).trans (hM n)⟩
    have hnot_ker : ¬ HasFiniteRadixKernel b hb center :=
      fun hk => hnot_lsb ((finite_radix_kernel_characterization_for_all_bases b hb center).1.mpr hk)
    have hnot_cov : forall S : List (Nat -> Bool), exists (k r : Nat), r < b ^ k ∧
        forall g : Nat -> Bool, g ∈ S -> exists n : Nat, center (b ^ k * n + r) ≠ g n := by
      intro S; apply Classical.byContradiction; intro hno
      apply hnot_ker; apply (finite_radix_kernel_characterization_for_all_bases b hb center).2.mpr
      refine ⟨S, fun k r hr => Classical.byContradiction fun hng => hno ⟨k, r, hr, fun g hg => ?_⟩⟩
      exact Classical.byContradiction fun hnn => hng ⟨g, hg, fun n => Classical.byContradiction fun hne => hnn ⟨n, hne⟩⟩
    exact ⟨hnot_lsb, hnot_msb, hnot_ker, hnot_cov⟩
  refine ⟨hcore, fun hP3V b hb => ?_, fun hP3 b hb => ?_⟩
  · have c := hcore (problem3Robust_of_problem3Verbal hP3V) b hb; exact ⟨c.1, c.2.1, c.2.2.1⟩
  · have c := hcore (problem3Robust_of_problem3 hP3) b hb; exact ⟨c.1, c.2.1, c.2.2.1⟩

/-! ### 5. Odd-Radix (`b = 3`) Discrete Cantor Middle-Thirds Witness & Aperiodic Model Separation (Headline 5) -/

def cantorTernaryAuxUr : Nat -> Nat -> Bool
  | 0, _ => true
  | _ + 1, 0 => true
  | fuel + 1, x + 1 => (!decide ((x + 1) % 3 = 1)) && cantorTernaryAuxUr fuel ((x + 1) / 3)

def cantorTernaryUr (n : Nat) : Bool := cantorTernaryAuxUr n n

private theorem cantorTernaryAuxUr_eq : forall (f1 f2 x : Nat), x ≤ f1 -> x ≤ f2 -> cantorTernaryAuxUr f1 x = cantorTernaryAuxUr f2 x
  | 0, f2, x, h1, _ => by
    have hx0 : x = 0 := by omega
    subst hx0; cases f2 <;> rfl
  | _ + 1, 0, x, _, h2 => by
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | _ + 1, _ + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, x + 1, h1, h2 => by
    dsimp only [cantorTernaryAuxUr]
    rw [cantorTernaryAuxUr_eq f1 f2 ((x + 1) / 3) (by omega) (by omega)]

private theorem cantorTernaryUr_step (m : Nat) :
    cantorTernaryUr (m + 1) = ((!decide ((m + 1) % 3 = 1)) && cantorTernaryUr ((m + 1) / 3)) := by
  unfold cantorTernaryUr
  change ((!decide ((m + 1) % 3 = 1)) && cantorTernaryAuxUr m ((m + 1) / 3)) = _
  rw [cantorTernaryAuxUr_eq m ((m + 1) / 3) ((m + 1) / 3) (by omega) (Nat.le_refl _)]

def cantorTernaryDFAUr : RadixAutomaton 3 where
  q := 1
  init := ⟨0, by decide⟩
  step := fun st d => if st.val == 1 || d.val == 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  out := fun st => st.val == 0

private theorem cantorTernaryDFAUr_trap : forall n : Nat, cantorTernaryDFAUr.evalFrom (by decide) ⟨1, by decide⟩ n = false := by
  intro n; induction n using Nat.strongRecOn with
  | ind y ih =>
    rcases y with _ | m
    · rfl
    · rw [evalFrom_pos_ur (by decide) cantorTernaryDFAUr ⟨1, by decide⟩ (Nat.succ_pos m)]
      have hst : cantorTernaryDFAUr.step ⟨1, by decide⟩ ⟨(m + 1) % 3, Nat.mod_lt (m + 1) (by decide)⟩ = ⟨1, by decide⟩ := rfl
      rw [hst]; exact ih ((m + 1) / 3) (Nat.div_lt_self (Nat.succ_pos m) (by decide))

private theorem cantorTernaryDFAUr_eval (n : Nat) : cantorTernaryDFAUr.eval (by decide) n = cantorTernaryUr n := by
  change cantorTernaryDFAUr.evalFrom (by decide) ⟨0, by decide⟩ n = cantorTernaryUr n
  induction n using Nat.strongRecOn with
  | ind y ih =>
    rcases y with _ | m
    · rfl
    · rw [evalFrom_pos_ur (by decide) cantorTernaryDFAUr ⟨0, by decide⟩ (Nat.succ_pos m), cantorTernaryUr_step m]
      by_cases h1 : (m + 1) % 3 = 1
      · have hst : cantorTernaryDFAUr.step ⟨0, by decide⟩ ⟨(m + 1) % 3, Nat.mod_lt (m + 1) (by decide)⟩ = ⟨1, by decide⟩ := by
          dsimp only [cantorTernaryDFAUr]; simp [h1]
        rw [hst, cantorTernaryDFAUr_trap]; simp [h1]
      · have hst : cantorTernaryDFAUr.step ⟨0, by decide⟩ ⟨(m + 1) % 3, Nat.mod_lt (m + 1) (by decide)⟩ = ⟨0, by decide⟩ := by
          dsimp only [cantorTernaryDFAUr]; simp [h1]
        rw [hst, ih ((m + 1) / 3) (Nat.div_lt_self (Nat.succ_pos m) (by decide))]; simp [h1]

private theorem cantorTernaryUr_two_mul_pow3 : forall m : Nat, cantorTernaryUr (2 * 3 ^ m) = true
  | 0 => rfl
  | m + 1 => by
    have hpos : 0 < 2 * 3 ^ m := by have := Nat.one_le_pow m 3 (by decide); omega
    have hexp : 2 * 3 ^ (m + 1) = (3 * (2 * 3 ^ m) - 1) + 1 := by rw [Nat.pow_succ]; omega
    rw [hexp, cantorTernaryUr_step, show (3 * (2 * 3 ^ m) - 1) + 1 = 3 * (2 * 3 ^ m) by omega]
    rw [Nat.mul_mod_right, Nat.mul_div_right _ (by decide)]
    simp [cantorTernaryUr_two_mul_pow3 m]

private theorem cantorTernaryUr_false_of_middle_third : forall (m x : Nat), 3 ^ m ≤ x -> x < 2 * 3 ^ m -> cantorTernaryUr x = false
  | 0, x, hlo, hhi => by
    have hx1 : x = 1 := by simp at hlo hhi; omega
    subst hx1; rfl
  | m + 1, x, hlo, hhi => by
    have hx_pos : 1 ≤ x := by have := Nat.one_le_pow (m + 1) 3 (by decide); omega
    rcases x with _ | xm
    · omega
    · rw [cantorTernaryUr_step]
      have hdiv_lo : 3 ^ m ≤ (xm + 1) / 3 := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ m) 3] at hlo
        exact (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.mul_comm]; exact hlo)
      have hdiv_hi : (xm + 1) / 3 < 2 * 3 ^ m := by
        rw [Nat.pow_succ] at hhi
        exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
      rw [cantorTernaryUr_false_of_middle_third m ((xm + 1) / 3) hdiv_lo hdiv_hi, Bool.and_false]

private theorem lt_three_pow_ur : forall m : Nat, m < 3 ^ m
  | 0 => by decide
  | m + 1 => by have ih := lt_three_pow_ur m; rw [Nat.pow_succ]; omega

/-- Odd-radix (`b = 3`) discrete Cantor middle-thirds separation: `cantorTernaryUr` is aperiodic
(`not EventuallyPeriodic`), `3`-automatic (`IsRadixAutomatic 3`), and computable in
`(2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1` steps on the 3-symbol binary one-tape
`Rule30Problem3.Machine` (`ternary_aperiodic_cantor_witness_and_model_separation`). -/
theorem ternary_aperiodic_cantor_witness_and_model_separation :
    ¬ EventuallyPeriodic cantorTernaryUr ∧
    IsRadixAutomatic 3 (by decide) cantorTernaryUr ∧
    Computes (radixMachine (by decide) cantorTernaryDFAUr) cantorTernaryUr
      (fun n => (2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1) := by
  have haper : ¬ EventuallyPeriodic cantorTernaryUr := by
    rintro ⟨T, P, hP, hper⟩
    let m := T + P
    have hm_lt : m < 3 ^ m := lt_three_pow_ur m
    let u := 2 * 3 ^ m - P
    have hu_T : T ≤ u := by dsimp only [u, m] at hm_lt ⊢; omega
    have hu_lo : 3 ^ m ≤ u := by dsimp only [u, m] at hm_lt ⊢; omega
    have hu_hi : u < 2 * 3 ^ m := by dsimp only [u, m] at hm_lt ⊢; omega
    have hu_add : u + P = 2 * 3 ^ m := by dsimp only [u, m] at hm_lt ⊢; omega
    have heq := hper u hu_T
    rw [hu_add, cantorTernaryUr_two_mul_pow3 m, cantorTernaryUr_false_of_middle_third m u hu_lo hu_hi] at heq
    nomatch heq
  refine ⟨haper, ⟨cantorTernaryDFAUr, cantorTernaryDFAUr_eval⟩, fun n => ?_⟩
  rw [← cantorTernaryDFAUr_eval n]
  exact (in_place_binary_short_division_radix_compiler (by decide) cantorTernaryDFAUr).2 n

end Ruliology.CellularAutomata.Rule30UniversalRadixAutomaticity
