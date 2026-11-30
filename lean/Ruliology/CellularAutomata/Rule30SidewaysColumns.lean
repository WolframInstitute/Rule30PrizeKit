module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Bitwise sideways column recurrence and multi-lane DFA mortality checker for `zrow`

`Rule30ZeroBoundary.zrow L t k` evolves a zero-boundary left half downward in time `t`. Packing each
time column `t ↦ zrow L t k` (`t < totT`) into a natural number turns the sideways inverse
`zrow_inv` into the three-operation bitwise column recurrence
`sideStep cm1 ck = (ck / 2) ^^^ (ck ||| cm1)` (`sideCol`).

- `sideCol_eq_zrow`: if `c1` matches `zrow L t 1` for `t < totT`, then `(sideCol c1 k).testBit t =
  zrow L t k` across the causal triangle `t + k ≤ totT` (and at `k = 0` for all `t`), for every
  horizon `totT` and depth `k`.
- `sideCol_zero_eq_init`, `sideCol_local`: bit `0` of `sideCol c1 k` recovers the initial cell `L k`
  for `1 ≤ k ≤ totT`, and bit `t` of `sideCol c1 k` depends only on bits `t .. t + k - 1` of `c1`.
- `simd_sideways_no_finSupp_of_dfa`, `simd_sideways_no_finSupp_mkMasks`: for **any** 1-indexed DFA
  `stepFn`, lane stride `stride`, batch capacity `cap ≥ 1`, width `wL`, and horizon `M ≥ 1` with
  `2 * M + 2 ≤ stride`, if `runAllDie` returns `true`, then no start `L` supported on `1 .. wL`
  satisfies `zrow L (2 * s) 1 = true` (`s < M`) while having its first `M` negated odd-tick readings
  accepted by `stepFn`. `mkLowMask` and `mkGuardMask` construct valid lane masks for every
  `stride ≥ 2` and `cap` (`checkMasksLoop_mkMasks`), and `psi_not_finSupp_le_of_dfa` applies the
  checker to `Rule30PeriodTwoSideways.Psi R` for any right half `R`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30SidewaysColumns

open Rule30ZeroBoundary
open Rule30PeriodTwoSideways (u Psi Psi_inX Psi_free)

/-! ### Section 1: Bitwise Helpers & Sideways Column Recurrence (`sideCol` <-> `zrow`) -/

private theorem testBit_zero_eq (n : Nat) : n.testBit 0 = (n % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem testBit_succ_eq (n i : Nat) : n.testBit (i + 1) = (n / 2).testBit i := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_succ_inside]

private theorem testBit_of_div_pow (n i : Nat) : n.testBit i = ((n / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

private theorem testBit_add_shift (n a b : Nat) : n.testBit (a + b) = (n / 2 ^ a).testBit b := by
  rw [testBit_of_div_pow, testBit_of_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem testBit_nat_xor (a b i : Nat) :
    (Nat.xor a b).testBit i = bne (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

private theorem testBit_nat_lor (a b i : Nat) :
    (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

private theorem testBit_nat_land (a b i : Nat) :
    (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

private theorem testBit_mod_pow2 (a w i : Nat) :
    (a % 2 ^ w).testBit i = (decide (i < w) && a.testBit i) :=
  Nat.testBit_mod_two_pow a w i

/-- Single-lane sideways ZBL step `C_{k+1} = (C_k / 2) ^^^ (C_k ||| C_{k-1})`. -/
def sideStep (cm1 ck : Nat) : Nat := Nat.xor (ck / 2) (Nat.lor ck cm1)

/-- Packed time column `C_k` reconstructed sideways from packed column-1 trace `c1`. -/
def sideCol (c1 : Nat) : Nat → Nat
  | 0 => 0
  | 1 => c1
  | k + 2 => sideStep (sideCol c1 k) (sideCol c1 (k + 1))

/-- **Sideways Column Conjugation (`sideCol_eq_zrow`):** if `c1` matches `zrow L t 1` for all
`t < totT`, then `(sideCol c1 k).testBit t = zrow L t k` across the causal triangle `t + k ≤ totT`
(and at `k = 0` for all `t`). -/
theorem sideCol_eq_zrow (L : Nat → Bool) (c1 totT : Nat)
    (hc1 : ∀ t, t < totT → c1.testBit t = zrow L t 1) :
    ∀ k t, (k = 0 ∨ t + k ≤ totT) → (sideCol c1 k).testBit t = zrow L t k
  | 0, t, _ => by simp [sideCol, zrow_wall]
  | 1, t, h => by
    rcases h with h0 | hle
    · omega
    · exact hc1 t (by omega)
  | k + 2, t, h => by
    have hle : t + (k + 2) ≤ totT := by rcases h with h0 | hle <;> omega
    have ih1 := sideCol_eq_zrow L c1 totT hc1 (k + 1) (t + 1) (Or.inr (by omega))
    have ih2 := sideCol_eq_zrow L c1 totT hc1 (k + 1) t (Or.inr (by omega))
    have ih0 : (sideCol c1 k).testBit t = zrow L t k := by
      cases k with
      | zero => exact sideCol_eq_zrow L c1 totT hc1 0 t (Or.inl rfl)
      | succ k' => exact sideCol_eq_zrow L c1 totT hc1 (k' + 1) t (Or.inr (by omega))
    dsimp only [sideCol, sideStep]
    rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq, ih1, ih2, ih0, zrow_inv]

/-- **Initial-Row Extraction (`sideCol_zero_eq_init`):** for every `k` with `1 ≤ k ≤ totT`, bit `0`
of `sideCol c1 k` equals `L k`. -/
theorem sideCol_zero_eq_init (L : Nat → Bool) (c1 totT : Nat)
    (hc1 : ∀ t, t < totT → c1.testBit t = zrow L t 1)
    {k : Nat} (hk1 : 1 ≤ k) (hkT : k ≤ totT) :
    (sideCol c1 k).testBit 0 = L k := by
  rw [sideCol_eq_zrow L c1 totT hc1 k 0 (Or.inr (by omega)), zrow_zero_of_pos L hk1]

/-- **Causal Locality of `sideCol` (`sideCol_local`):** bit `t` of `sideCol c1 k` depends only on
bits `t .. t + k - 1` of `c1`, for every depth `k` and time `t`. -/
theorem sideCol_local (c1 c1' : Nat) :
    ∀ k t, (∀ j, j < k → c1.testBit (t + j) = c1'.testBit (t + j)) →
      (sideCol c1 k).testBit t = (sideCol c1' k).testBit t
  | 0, _, _ => rfl
  | 1, t, h => by simpa [sideCol] using h 0 (by omega)
  | k + 2, t, h => by
    have ih1 := sideCol_local c1 c1' (k + 1) (t + 1) (fun j hj => by
      simpa [show t + 1 + j = t + (j + 1) by omega] using h (j + 1) (by omega))
    have ih2 := sideCol_local c1 c1' (k + 1) t (fun j hj => h j (by omega))
    have ih0 := sideCol_local c1 c1' k t (fun j hj => h j (by omega))
    dsimp only [sideCol, sideStep]
    rw [testBit_nat_xor, testBit_nat_xor, testBit_nat_lor, testBit_nat_lor,
        ← testBit_succ_eq, ← testBit_succ_eq, ih1, ih2, ih0]

/-! ### Section 2: Multi-Lane Bit-Parallel Sideways Checker & Parametric Lane Masks -/

/-- Multi-lane bitwise sideways loop over `rem` steps from column `k`, accumulating bit `0` hits at
depths `k + 1 > wL` into `hit` and testing `hit == lowM`. -/
def simdLoop (wL guardM lowM : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, hit => hit == lowM
  | rem + 1, k, cm1, ck, hit =>
    let ck1 := Nat.xor (Nat.land (ck / 2) guardM) (Nat.lor ck cm1)
    let nhit := if Nat.blt wL (k + 1) then Nat.lor hit (Nat.land ck1 lowM) else hit
    simdLoop wL guardM lowM rem (k + 1) ck ck1 nhit

/-- Flush a packed batch of `cnt ≤ cap` candidate column-1 traces (`stride` bits per lane). -/
def flushSIMD (stride cap lowFull guardFull wL totT cnt packed : Nat) : Bool :=
  if cnt == 0 then true
  else if cnt == cap then
    simdLoop wL guardFull lowFull (totT - 1) 1 0 packed 0
  else
    let m := 2 ^ (stride * cnt)
    simdLoop wL (guardFull % m) (lowFull % m) (totT - 1) 1 0 packed 0

/-- Append one candidate column-1 trace `c1` to the batch accumulator, flushing when `ncnt == cap`. -/
def addLeafSIMD (stride cap powS lowFull guardFull wL totT c1 : Nat) :
    Option (Nat × Nat) → Option (Nat × Nat)
  | none => none
  | some (cnt, packed) =>
    let ncnt := cnt + 1
    let npacked := packed * powS + c1
    if ncnt == cap then
      if flushSIMD stride cap lowFull guardFull wL totT ncnt npacked then some (0, 0) else none
    else some (ncnt, npacked)

/-- Depth-first enumeration of `M`-step paths of `stepFn` (`0` = dead, `1` = start), building each
`2 * M`-bit column-1 trace `c1` (`1` at even ticks, `!b` at odd ticks) and batching into `addLeafSIMD`. -/
def dfsSIMD (stepFn : Nat → Bool → Nat) (stride cap powS lowFull guardFull wL totT : Nat) :
    Nat → Nat → Nat → Nat → Option (Nat × Nat) → Option (Nat × Nat)
  | _, 0, _, _, st => st
  | _, _, _, _, none => none
  | 0, _ + 1, _, c1, st => addLeafSIMD stride cap powS lowFull guardFull wL totT c1 st
  | m + 1, q + 1, twoPow, c1, st =>
    let cEven := c1 + twoPow
    let pOdd := 2 * twoPow
    let st1 := dfsSIMD stepFn stride cap powS lowFull guardFull wL totT m (stepFn (q + 1) false) (2 * pOdd) (cEven + pOdd) st
    dfsSIMD stepFn stride cap powS lowFull guardFull wL totT m (stepFn (q + 1) true) (2 * pOdd) cEven st1

/-- Top-level multi-lane sideways mortality check for `stepFn` at width `wL` and horizon `M`. -/
def runAllDie (stepFn : Nat → Bool → Nat) (stride cap lowFull guardFull wL totT M : Nat) : Bool :=
  match dfsSIMD stepFn stride cap (2 ^ stride) lowFull guardFull wL totT M 1 1 0 (some (0, 0)) with
  | none => false
  | some (cnt, packed) => flushSIMD stride cap lowFull guardFull wL totT cnt packed

/-- Boolean validator for precomputed `lowFull` and `guardFull` lane masks. -/
def checkMasksLoop (stride lowFull guardFull : Nat) : Nat → Bool
  | 0 => true
  | idx + 1 =>
    let r := idx % stride
    let ok := (lowFull.testBit idx == (r == 0)) &&
              (guardFull.testBit idx == Nat.blt r (stride - 1))
    if ok then checkMasksLoop stride lowFull guardFull idx else false

/-- Parametric lane-low-bit mask (`1` at bit `stride * j` for `0 ≤ j < cap`). -/
def mkLowMask (stride : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => mkLowMask stride c * 2 ^ stride + 1

/-- Parametric lane-guard mask (`1` on bits `0 .. stride - 2` of each lane `0 ≤ j < cap`). -/
def mkGuardMask (stride : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => mkGuardMask stride c * 2 ^ stride + (2 ^ (stride - 1) - 1)

private theorem testBit_mul_pow_add_zero {stride packed c1 t : Nat}
    (hc1 : c1 < 2 ^ stride) (ht : t < stride) :
    (packed * 2 ^ stride + c1).testBit t = c1.testBit t := by
  have hm1 := testBit_mod_pow2 (packed * 2 ^ stride + c1) stride t
  simp only [ht, decide_true, Bool.true_and] at hm1
  have hmod : (packed * 2 ^ stride + c1) % 2 ^ stride = c1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1]
  rw [← hm1, hmod]

private theorem testBit_mul_pow_add_succ {stride packed c1 j t : Nat}
    (hc1 : c1 < 2 ^ stride) :
    (packed * 2 ^ stride + c1).testBit (stride * (j + 1) + t) =
      packed.testBit (stride * j + t) := by
  have hexp : stride * (j + 1) + t = stride + (stride * j + t) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (stride * j) stride, Nat.add_assoc]
  rw [hexp, testBit_add_shift]
  have hpos : 0 < 2 ^ stride := Nat.two_pow_pos stride
  have hdiv : (packed * 2 ^ stride + c1) / 2 ^ stride = packed := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc1, Nat.zero_add]
  rw [hdiv]

private theorem testBit_two_pow_sub_one : ∀ (n t : Nat),
    (2 ^ n - 1).testBit t = decide (t < n)
  | 0, t => by simp
  | n + 1, 0 => by
    rw [testBit_zero_eq]
    have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    have heq : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      rw [Nat.pow_succ']; omega
    rw [heq]; simp
  | n + 1, t + 1 => by
    rw [testBit_succ_eq]
    have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
      rw [Nat.pow_succ']; omega
    rw [hdiv, testBit_two_pow_sub_one n t]
    by_cases h : t < n <;> simp [h, show (t + 1 < n + 1) ↔ t < n by omega]

private theorem mkLowMask_testBit {stride : Nat} (hS : 1 ≤ stride) :
    ∀ (cap j t : Nat), j < cap → t < stride →
      (mkLowMask stride cap).testBit (stride * j + t) = (t == 0)
  | 0, _, _, hj, _ => by omega
  | c + 1, 0, t, _, ht => by
    simp only [mkLowMask, Nat.mul_zero, Nat.zero_add]
    have h1 : 1 < 2 ^ stride := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) hS)
    rw [testBit_mul_pow_add_zero h1 ht]
    cases t with
    | zero => rfl
    | succ t' => rw [testBit_succ_eq]; simp
  | c + 1, j + 1, t, hj, ht => by
    simp only [mkLowMask]
    have h1 : 1 < 2 ^ stride := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) hS)
    rw [testBit_mul_pow_add_succ h1]
    exact mkLowMask_testBit hS c j t (by omega) ht

private theorem mkGuardMask_testBit {stride : Nat} (hS : 1 ≤ stride) :
    ∀ (cap j t : Nat), j < cap → t < stride →
      (mkGuardMask stride cap).testBit (stride * j + t) = decide (t < stride - 1)
  | 0, _, _, hj, _ => by omega
  | c + 1, 0, t, _, ht => by
    simp only [mkGuardMask, Nat.mul_zero, Nat.zero_add]
    have hlt : 2 ^ (stride - 1) - 1 < 2 ^ stride := by
      have hle : 2 ^ (stride - 1) ≤ 2 ^ stride := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 2 ^ (stride - 1) := Nat.two_pow_pos (stride - 1)
      omega
    rw [testBit_mul_pow_add_zero hlt ht, testBit_two_pow_sub_one]
  | c + 1, j + 1, t, hj, ht => by
    simp only [mkGuardMask]
    have hlt : 2 ^ (stride - 1) - 1 < 2 ^ stride := by
      have hle : 2 ^ (stride - 1) ≤ 2 ^ stride := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 2 ^ (stride - 1) := Nat.two_pow_pos (stride - 1)
      omega
    rw [testBit_mul_pow_add_succ hlt]
    exact mkGuardMask_testBit hS c j t (by omega) ht

/-- **Universal Soundness of `mkLowMask` and `mkGuardMask` (`checkMasksLoop_mkMasks`):** for every
`stride ≥ 1` and every `cap`, `mkLowMask stride cap` and `mkGuardMask stride cap` pass
`checkMasksLoop`. -/
theorem checkMasksLoop_mkMasks {stride : Nat} (hS : 1 ≤ stride) (cap : Nat) :
    checkMasksLoop stride (mkLowMask stride cap) (mkGuardMask stride cap) (stride * cap) = true := by
  have gen : ∀ N, N ≤ stride * cap →
      checkMasksLoop stride (mkLowMask stride cap) (mkGuardMask stride cap) N = true := by
    intro N
    induction N with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      dsimp only [checkMasksLoop]
      let j := n / stride
      let t := n % stride
      have ht : t < stride := Nat.mod_lt n (by omega)
      have hdiv : stride * j + t = n := Nat.div_add_mod n stride
      have hj : j < cap := by
        by_cases hlt : j < cap
        · exact hlt
        · exfalso
          have hmul : stride * cap ≤ stride * j := Nat.mul_le_mul_left stride (by omega)
          omega
      have hlow := mkLowMask_testBit hS cap j t hj ht
      have hgrd := mkGuardMask_testBit hS cap j t hj ht
      rw [hdiv] at hlow hgrd
      have hblt_eq : Nat.blt t (stride - 1) = decide (t < stride - 1) := by
        have aux : ∀ a b : Nat, Nat.blt a b = decide (a < b) := by
          intro a b; unfold Nat.blt
          cases hb : Nat.ble a.succ b with
          | false =>
            have hnlt : ¬ a < b := fun hlt' => by
              rw [Nat.ble_eq_true_of_le hlt'] at hb; exact Bool.noConfusion hb
            simp [hnlt]
          | true =>
            have hlt' : a < b := Nat.le_of_ble_eq_true hb
            simp [hlt']
        exact aux t (stride - 1)
      dsimp only [t] at hlow hgrd hblt_eq
      rw [hlow, hgrd, hblt_eq]
      simp [ih (by omega)]
  exact gen (stride * cap) (Nat.le_refl _)

/-! ### Section 3: Universal Soundness of the Multi-Lane Sideways Checker -/

private theorem checkMasksLoop_mem (stride lowFull guardFull : Nat) :
    ∀ N idx, checkMasksLoop stride lowFull guardFull N = true → idx < N →
      lowFull.testBit idx = (idx % stride == 0) ∧
      guardFull.testBit idx = decide (idx % stride < stride - 1)
  | 0, _, _, hlt => by omega
  | N + 1, idx, hchk, hlt => by
    dsimp only [checkMasksLoop] at hchk
    cases hb : ((lowFull.testBit N == (N % stride == 0)) &&
                (guardFull.testBit N == Nat.blt (N % stride) (stride - 1)))
    · rw [hb] at hchk; simp at hchk
    · rw [hb] at hchk; simp only [↓reduceIte] at hchk
      by_cases heq : idx = N
      · subst heq
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        refine ⟨hb.1, ?_⟩
        rw [hb.2]
        cases hb' : Nat.blt (idx % stride) (stride - 1) with
        | false =>
          have hnlt : ¬ idx % stride < stride - 1 := by
            intro hlt'
            have ht : Nat.blt (idx % stride) (stride - 1) = true := Nat.ble_eq_true_of_le hlt'
            rw [hb'] at ht; exact Bool.noConfusion ht
          simp [hnlt]
        | true =>
          have hlt' : idx % stride < stride - 1 := Nat.le_of_ble_eq_true hb'
          simp [hlt']
      · exact checkMasksLoop_mem stride lowFull guardFull N idx hchk (by omega)

private theorem pow_step_twoPow {twoPow m totT : Nat}
    (hpow : twoPow * 2 ^ (2 * (m + 1)) = 2 ^ totT) :
    (2 * (2 * twoPow)) * 2 ^ (2 * m) = 2 ^ totT := by
  calc
    (2 * (2 * twoPow)) * 2 ^ (2 * m)
      = (4 * twoPow) * 2 ^ (2 * m) := by congr 1; omega
    _ = twoPow * (4 * 2 ^ (2 * m)) := by rw [Nat.mul_comm 4 twoPow, Nat.mul_assoc]
    _ = twoPow * (2 ^ 2 * 2 ^ (2 * m)) := rfl
    _ = twoPow * 2 ^ (2 * (m + 1)) := by
          rw [← Nat.pow_add, show 2 + 2 * m = 2 * (m + 1) by omega]
    _ = 2 ^ totT := hpow

private theorem simdLoop_false_of_lane {stride wL guardM lowM totT w j : Nat}
    (hS : totT + 2 ≤ stride)
    (hlow0 : lowM.testBit (stride * j) = true)
    (hguard : ∀ t, t < stride - 1 → guardM.testBit (stride * j + t) = true)
    (hw_dead : ∀ k, wL < k → k ≤ totT → (sideCol w k).testBit 0 = false) :
    ∀ rem k cm1 ck hit,
      1 ≤ k → k + rem = totT →
      (∀ t, t + k ≤ stride - 1 → ck.testBit (stride * j + t) = (sideCol w k).testBit t) →
      (∀ t, t + (k - 1) ≤ stride - 1 → cm1.testBit (stride * j + t) = (sideCol w (k - 1)).testBit t) →
      hit.testBit (stride * j) = false →
      simdLoop wL guardM lowM rem k cm1 ck hit = false
  | 0, k, _, _, hit, _, _, _, _, hhit => by
    dsimp only [simdLoop]
    cases heq : (hit == lowM)
    · rfl
    · simp only [beq_iff_eq] at heq
      rw [heq, hlow0] at hhit
      exact Bool.noConfusion hhit
  | rem + 1, k, cm1, ck, hit, hk1, hsum, hck, hcm1, hhit => by
    dsimp only [simdLoop]
    let ck1 := Nat.xor (Nat.land (ck / 2) guardM) (Nat.lor ck cm1)
    let nhit := if Nat.blt wL (k + 1) then Nat.lor hit (Nat.land ck1 lowM) else hit
    have hck1 : ∀ t, t + (k + 1) ≤ stride - 1 →
        ck1.testBit (stride * j + t) = (sideCol w (k + 1)).testBit t := by
      intro t ht
      have ht_lt : t < stride - 1 := by omega
      dsimp only [ck1]
      rw [testBit_nat_xor, testBit_nat_land, testBit_nat_lor, hguard t ht_lt, Bool.and_true,
          ← testBit_succ_eq, show stride * j + t + 1 = stride * j + (t + 1) by omega,
          hck (t + 1) (by omega), hck t (by omega), hcm1 t (by omega)]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      dsimp only [sideCol, sideStep]
      rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hnhit : nhit.testBit (stride * j) = false := by
      dsimp only [nhit]
      cases hblt : Nat.blt wL (k + 1)
      · exact hhit
      · simp only [↓reduceIte]
        have hwL_lt : wL < k + 1 := Nat.le_of_ble_eq_true hblt
        have hk1_le : k + 1 ≤ totT := by omega
        have h0 := hck1 0 (by omega)
        simp only [Nat.add_zero] at h0
        rw [testBit_nat_lor, testBit_nat_land, hhit, h0, hw_dead (k + 1) hwL_lt hk1_le]
        rfl
    apply simdLoop_false_of_lane hS hlow0 hguard hw_dead rem (k + 1) ck ck1 nhit
      (by omega) (by omega) hck1
    · simpa [Nat.add_sub_cancel] using hck
    · exact hnhit

private theorem flushSIMD_false_of_lane {stride cap lowFull guardFull wL totT w cnt packed j : Nat}
    (hmasks : checkMasksLoop stride lowFull guardFull (stride * cap) = true)
    (htot : 1 ≤ totT) (hS : totT + 2 ≤ stride)
    (hcnt : cnt ≤ cap) (hj : j < cnt)
    (_hw_lt : w < 2 ^ totT)
    (hlane : ∀ t, t < stride → packed.testBit (stride * j + t) = w.testBit t)
    (hw_dead : ∀ k, wL < k → k ≤ totT → (sideCol w k).testBit 0 = false) :
    flushSIMD stride cap lowFull guardFull wL totT cnt packed = false := by
  have hcnt_pos : cnt ≠ 0 := by omega
  have hmod_idx : ∀ t, t < stride → (stride * j + t) % stride = t := by
    intro t ht
    rw [Nat.add_comm, Nat.mul_comm stride j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  have hidx_cap : ∀ t, t < stride → stride * j + t < stride * cap := by
    intro t ht
    have hle : j + 1 ≤ cap := by omega
    have hmul : stride * (j + 1) ≤ stride * cap := Nat.mul_le_mul_left stride hle
    have hexp : stride * (j + 1) = stride * j + stride := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hidx_cnt : ∀ t, t < stride → stride * j + t < stride * cnt := by
    intro t ht
    have hle : j + 1 ≤ cnt := by omega
    have hmul : stride * (j + 1) ≤ stride * cnt := Nat.mul_le_mul_left stride hle
    have hexp : stride * (j + 1) = stride * j + stride := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hck_init : ∀ t, t + 1 ≤ stride - 1 → packed.testBit (stride * j + t) = (sideCol w 1).testBit t := by
    intro t ht; exact hlane t (by omega)
  have hcm1_init : ∀ t, t + 0 ≤ stride - 1 → (0 : Nat).testBit (stride * j + t) = (sideCol w 0).testBit t := by
    intro t _; simp [sideCol]
  unfold flushSIMD
  simp only [beq_iff_eq, hcnt_pos, ↓reduceIte]
  by_cases hcap : cnt = cap
  · simp only [hcap, ↓reduceIte]
    have hm0 := (checkMasksLoop_mem stride lowFull guardFull (stride * cap) (stride * j + 0)
      hmasks (hidx_cap 0 (by omega))).1
    rw [hmod_idx 0 (by omega)] at hm0
    simp only [Nat.add_zero, beq_self_eq_true] at hm0
    have hmg : ∀ t, t < stride - 1 → guardFull.testBit (stride * j + t) = true := by
      intro t ht
      have hg := (checkMasksLoop_mem stride lowFull guardFull (stride * cap) (stride * j + t)
        hmasks (hidx_cap t (by omega))).2
      rw [hmod_idx t (by omega)] at hg
      simpa [ht] using hg
    exact simdLoop_false_of_lane hS hm0 hmg hw_dead (totT - 1) 1 0 packed 0
      (Nat.le_refl 1) (by omega) hck_init hcm1_init (by simp)
  · simp only [hcap, ↓reduceIte]
    let m := 2 ^ (stride * cnt)
    have hm0 : (lowFull % m).testBit (stride * j) = true := by
      have hlt_m := hidx_cnt 0 (by omega)
      simp only [Nat.add_zero] at hlt_m
      dsimp only [m]
      rw [testBit_mod_pow2]
      simp only [hlt_m, decide_true, Bool.true_and]
      have hm := (checkMasksLoop_mem stride lowFull guardFull (stride * cap) (stride * j + 0)
        hmasks (hidx_cap 0 (by omega))).1
      rw [hmod_idx 0 (by omega)] at hm
      simpa using hm
    have hmg : ∀ t, t < stride - 1 → (guardFull % m).testBit (stride * j + t) = true := by
      intro t ht
      have hlt_m := hidx_cnt t (by omega)
      dsimp only [m]
      rw [testBit_mod_pow2]
      simp only [hlt_m, decide_true, Bool.true_and]
      have hg := (checkMasksLoop_mem stride lowFull guardFull (stride * cap) (stride * j + t)
        hmasks (hidx_cap t (by omega))).2
      rw [hmod_idx t (by omega)] at hg
      simpa [ht] using hg
    exact simdLoop_false_of_lane hS hm0 hmg hw_dead (totT - 1) 1 0 packed 0
      (Nat.le_refl 1) (by omega) hck_init hcm1_init (by simp)

private def HasWitness (stride cap w : Nat) (st : Option (Nat × Nat)) : Prop :=
  ∃ cnt packed j, st = some (cnt, packed) ∧ cnt < cap ∧ j < cnt ∧
    ∀ t, t < stride → packed.testBit (stride * j + t) = w.testBit t

private def Tainted (stride cap w : Nat) (st : Option (Nat × Nat)) : Prop :=
  st = none ∨ HasWitness stride cap w st

private def StateBounded (cap : Nat) (st : Option (Nat × Nat)) : Prop :=
  match st with
  | none => True
  | some (cnt, _) => cnt < cap

private theorem addLeafSIMD_bounded {stride cap lowFull guardFull wL totT c1 : Nat}
    (hcap : 1 ≤ cap) {st : Option (Nat × Nat)} (hb : StateBounded cap st) :
    StateBounded cap (addLeafSIMD stride cap (2 ^ stride) lowFull guardFull wL totT c1 st) := by
  cases st with
  | none => trivial
  | some p =>
    rcases p with ⟨cnt, packed⟩
    dsimp only [StateBounded] at hb
    dsimp only [addLeafSIMD]
    by_cases heq : cnt + 1 = cap
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      cases hfl : flushSIMD stride cap lowFull guardFull wL totT cap (packed * 2 ^ stride + c1) with
      | false => simp [StateBounded]
      | true => simp [StateBounded]; omega
    · simp only [beq_iff_eq, heq, ↓reduceIte, StateBounded]
      omega

private theorem dfsSIMD_bounded (stepFn : Nat → Bool → Nat)
    {stride cap lowFull guardFull wL totT : Nat} (hcap : 1 ≤ cap) :
    ∀ m q twoPow c1 st,
      twoPow * 2 ^ (2 * m) = 2 ^ totT → c1 < twoPow → totT + 2 ≤ stride →
      StateBounded cap st →
      StateBounded cap (dfsSIMD stepFn stride cap (2 ^ stride) lowFull guardFull wL totT m q twoPow c1 st)
  | m, 0, _, _, st, _, _, _, hb => by cases m <;> cases st <;> exact hb
  | 0, _ + 1, _, c1, st, _, _, _, hb => by
    cases st with
    | none => trivial
    | some _ => exact addLeafSIMD_bounded hcap hb
  | m + 1, q + 1, twoPow, c1, st, hpow, hc1, hS, hb => by
    cases st with
    | none => trivial
    | some p =>
      dsimp only [dfsSIMD]
      have hpow' := pow_step_twoPow hpow
      have hb1 := dfsSIMD_bounded stepFn (lowFull := lowFull) (guardFull := guardFull) (wL := wL)
        hcap m (stepFn (q + 1) false) (2 * (2 * twoPow))
        (c1 + twoPow + 2 * twoPow) (some p) hpow' (by omega) hS hb
      exact dfsSIMD_bounded stepFn hcap m (stepFn (q + 1) true) (2 * (2 * twoPow))
        (c1 + twoPow) _ hpow' (by omega) hS hb1

private theorem addLeafSIMD_preserves_tainted {stride cap lowFull guardFull wL totT w c1 : Nat}
    (hmasks : checkMasksLoop stride lowFull guardFull (stride * cap) = true)
    (htot : 1 ≤ totT) (hS : totT + 2 ≤ stride) (hw_lt : w < 2 ^ totT)
    (hw_dead : ∀ k, wL < k → k ≤ totT → (sideCol w k).testBit 0 = false)
    (hc1 : c1 < 2 ^ stride) {st : Option (Nat × Nat)}
    (ht : Tainted stride cap w st) :
    Tainted stride cap w (addLeafSIMD stride cap (2 ^ stride) lowFull guardFull wL totT c1 st) := by
  rcases ht with rfl | ⟨cnt, packed, j, rfl, hcnt, hj, hlane⟩
  · exact Or.inl rfl
  · dsimp only [addLeafSIMD]
    have hshift : ∀ t, t < stride →
        (packed * 2 ^ stride + c1).testBit (stride * (j + 1) + t) = w.testBit t := by
      intro t ht
      rw [testBit_mul_pow_add_succ hc1, hlane t ht]
    by_cases heq : cnt + 1 = cap
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      have hf := flushSIMD_false_of_lane hmasks htot hS (by omega) (show j + 1 < cap by omega)
        hw_lt hshift hw_dead
      rw [heq] at *
      rw [hf]; exact Or.inl rfl
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      exact Or.inr ⟨cnt + 1, packed * 2 ^ stride + c1, j + 1, rfl, by omega, by omega, hshift⟩

private theorem addLeafSIMD_intro_tainted {stride cap lowFull guardFull wL totT w : Nat}
    (hmasks : checkMasksLoop stride lowFull guardFull (stride * cap) = true)
    (htot : 1 ≤ totT) (hS : totT + 2 ≤ stride) (hw_lt : w < 2 ^ totT)
    (hw_dead : ∀ k, wL < k → k ≤ totT → (sideCol w k).testBit 0 = false)
    {st : Option (Nat × Nat)} (hb : StateBounded cap st) :
    Tainted stride cap w (addLeafSIMD stride cap (2 ^ stride) lowFull guardFull wL totT w st) := by
  cases st with
  | none => exact Or.inl rfl
  | some p =>
    rcases p with ⟨cnt, packed⟩
    dsimp only [StateBounded] at hb
    dsimp only [addLeafSIMD]
    have hw_S : w < 2 ^ stride :=
      Nat.lt_trans hw_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hlane0 : ∀ t, t < stride →
        (packed * 2 ^ stride + w).testBit (stride * 0 + t) = w.testBit t := by
      intro t ht
      simp only [Nat.mul_zero, Nat.zero_add]
      exact testBit_mul_pow_add_zero hw_S ht
    by_cases heq : cnt + 1 = cap
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      have hf := flushSIMD_false_of_lane hmasks htot hS (by omega) (show 0 < cap by omega)
        hw_lt hlane0 hw_dead
      rw [heq] at *
      rw [hf]; exact Or.inl rfl
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      exact Or.inr ⟨cnt + 1, packed * 2 ^ stride + w, 0, rfl, by omega, by omega, hlane0⟩

private theorem dfsSIMD_preserves_tainted (stepFn : Nat → Bool → Nat)
    {stride cap lowFull guardFull wL totT w : Nat}
    (hmasks : checkMasksLoop stride lowFull guardFull (stride * cap) = true)
    (htot : 1 ≤ totT) (hS : totT + 2 ≤ stride) (hw_lt : w < 2 ^ totT)
    (hw_dead : ∀ k, wL < k → k ≤ totT → (sideCol w k).testBit 0 = false) :
    ∀ m q twoPow c1 st,
      twoPow * 2 ^ (2 * m) = 2 ^ totT → c1 < twoPow →
      Tainted stride cap w st →
      Tainted stride cap w (dfsSIMD stepFn stride cap (2 ^ stride) lowFull guardFull wL totT m q twoPow c1 st)
  | m, 0, _, _, st, _, _, ht => by cases m <;> cases st <;> exact ht
  | 0, _ + 1, twoPow, c1, st, hpow, hc1, ht => by
    cases st with
    | none => exact Or.inl rfl
    | some _ =>
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at hpow
      have hc1_T : c1 < 2 ^ totT := by rw [← hpow]; exact hc1
      have hc1_S : c1 < 2 ^ stride :=
        Nat.lt_trans hc1_T (Nat.pow_lt_pow_right (by decide) (by omega))
      exact addLeafSIMD_preserves_tainted hmasks htot hS hw_lt hw_dead hc1_S ht
  | m + 1, q + 1, twoPow, c1, st, hpow, hc1, ht => by
    cases st with
    | none => exact Or.inl rfl
    | some p =>
      dsimp only [dfsSIMD]
      have hpow' := pow_step_twoPow hpow
      have ht1 := dfsSIMD_preserves_tainted stepFn hmasks htot hS hw_lt hw_dead m
        (stepFn (q + 1) false) (2 * (2 * twoPow)) (c1 + twoPow + 2 * twoPow) (some p) hpow' (by omega) ht
      exact dfsSIMD_preserves_tainted stepFn hmasks htot hS hw_lt hw_dead m
        (stepFn (q + 1) true) (2 * (2 * twoPow)) (c1 + twoPow) _ hpow' (by omega) ht1

/-- Standard 1-indexed DFA acceptance on `List Bool`. -/
def dfaAccepts (stepFn : Nat → Bool → Nat) : Nat → List Bool → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | q + 1, b :: bs => dfaAccepts stepFn (stepFn (q + 1) b) bs

/-- Length-`len` slice `f start, ..., f (start + len - 1)` of a boolean stream. -/
def streamSlice (f : Nat → Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | start, len + 1 => f start :: streamSlice f (start + 1) len

private def buildCol1 (ks : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, c1 => c1
  | m + 1, s, c1 =>
    let twoPow := 2 ^ (2 * s)
    let nextC := if ks s then c1 + twoPow else c1 + twoPow + 2 * twoPow
    buildCol1 ks m (s + 1) nextC

private theorem buildCol1_lt (ks : Nat → Bool) :
    ∀ m s c1, c1 < 2 ^ (2 * s) → buildCol1 ks m s c1 < 2 ^ (2 * (s + m))
  | 0, _, c1, hc1 => by dsimp only [buildCol1, Nat.add_zero]; exact hc1
  | m + 1, s, c1, hc1 => by
    dsimp only [buildCol1]
    have hpow : 2 ^ (2 * (s + 1)) = 4 * 2 ^ (2 * s) := by
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, Nat.pow_add]; omega
    have hnc : (if ks s then c1 + 2 ^ (2 * s) else c1 + 2 ^ (2 * s) + 2 * 2 ^ (2 * s)) < 2 ^ (2 * (s + 1)) := by
      cases ks s <;> simp <;> omega
    simpa [show s + 1 + m = s + (m + 1) by omega] using buildCol1_lt ks m (s + 1) _ hnc

private theorem buildCol1_low_bits (ks : Nat → Bool) :
    ∀ m s c1 t, c1 < 2 ^ (2 * s) → t < 2 * s → (buildCol1 ks m s c1).testBit t = c1.testBit t
  | 0, _, _, _, _, _ => rfl
  | m + 1, s, c1, t, hc1, ht => by
    dsimp only [buildCol1]
    let twoPow := 2 ^ (2 * s)
    let nextC := if ks s then c1 + twoPow else c1 + twoPow + 2 * twoPow
    have hpow : 2 ^ (2 * (s + 1)) = 4 * twoPow := by
      dsimp only [twoPow]
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, Nat.pow_add]; omega
    have hnc_lt : nextC < 2 ^ (2 * (s + 1)) := by
      dsimp only [nextC]; cases ks s <;> simp <;> omega
    rw [buildCol1_low_bits ks m (s + 1) nextC t hnc_lt (by omega)]
    have hm1 := testBit_mod_pow2 nextC (2 * s) t
    have hm2 := testBit_mod_pow2 c1 (2 * s) t
    simp only [ht, decide_true, Bool.true_and] at hm1 hm2
    have hmod : nextC % 2 ^ (2 * s) = c1 % 2 ^ (2 * s) := by
      dsimp only [nextC, twoPow]
      cases ks s with
      | true =>
        simp only [↓reduceIte]
        have heq : c1 + 2 ^ (2 * s) = c1 + 1 * 2 ^ (2 * s) := by omega
        rw [heq, Nat.add_mul_mod_self_right]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : c1 + 2 ^ (2 * s) + 2 * 2 ^ (2 * s) = c1 + 3 * 2 ^ (2 * s) := by omega
        rw [heq, Nat.add_mul_mod_self_right]
    rw [← hm1, hmod, hm2]

private theorem buildCol1_step_bits (ks : Nat → Bool) :
    ∀ m s c1, c1 < 2 ^ (2 * s) →
      (buildCol1 ks (m + 1) s c1).testBit (2 * s) = true ∧
      (buildCol1 ks (m + 1) s c1).testBit (2 * s + 1) = !ks s := by
  intro m s c1 hc1
  dsimp only [buildCol1]
  let twoPow := 2 ^ (2 * s)
  let nextC := if ks s then c1 + twoPow else c1 + twoPow + 2 * twoPow
  have hpow : 2 ^ (2 * (s + 1)) = 4 * twoPow := by
    dsimp only [twoPow]
    rw [show 2 * (s + 1) = 2 * s + 2 by omega, Nat.pow_add]; omega
  have hnc_lt : nextC < 2 ^ (2 * (s + 1)) := by
    dsimp only [nextC]; cases ks s <;> simp <;> omega
  rw [buildCol1_low_bits ks m (s + 1) nextC (2 * s) hnc_lt (by omega),
      buildCol1_low_bits ks m (s + 1) nextC (2 * s + 1) hnc_lt (by omega)]
  have hpos : 0 < twoPow := Nat.two_pow_pos (2 * s)
  rw [testBit_of_div_pow nextC (2 * s), testBit_of_div_pow nextC (2 * s + 1)]
  have hp2 : 2 ^ (2 * s + 1) = 2 * twoPow := by
    dsimp only [twoPow]; rw [Nat.pow_succ']
  change ((nextC / twoPow) % 2 == 1) = true ∧ ((nextC / 2 ^ (2 * s + 1)) % 2 == 1) = !ks s
  rw [hp2]
  dsimp only [nextC]
  cases ks s with
  | true =>
    simp only [↓reduceIte, Bool.not_true]
    have hd1 : (c1 + twoPow) / twoPow = 1 := by
      have heq : c1 + twoPow = c1 + 1 * twoPow := by omega
      rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc1]
    have hd2 : (c1 + twoPow) / (2 * twoPow) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hd1, hd2]; decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have hd1 : (c1 + twoPow + 2 * twoPow) / twoPow = 3 := by
      have heq : c1 + twoPow + 2 * twoPow = c1 + 3 * twoPow := by omega
      rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc1]
    have hd2 : (c1 + twoPow + 2 * twoPow) / (2 * twoPow) = 1 := by
      have heq : c1 + twoPow + 2 * twoPow = (c1 + twoPow) + 1 * (2 * twoPow) := by omega
      have hp2_pos : 0 < 2 * twoPow := by omega
      rw [heq, Nat.add_mul_div_right _ _ hp2_pos, Nat.div_eq_of_lt (by omega)]
    rw [hd1, hd2]; decide

private theorem buildCol1_all_bits (ks : Nat → Bool) (M : Nat) :
    ∀ s, s < M →
      (buildCol1 ks M 0 0).testBit (2 * s) = true ∧
      (buildCol1 ks M 0 0).testBit (2 * s + 1) = !ks s := by
  have gen : ∀ m s0 c1 j, c1 < 2 ^ (2 * s0) → j < m →
      (buildCol1 ks m s0 c1).testBit (2 * (s0 + j)) = true ∧
      (buildCol1 ks m s0 c1).testBit (2 * (s0 + j) + 1) = !ks (s0 + j) := by
    intro m
    induction m with
    | zero => intros; omega
    | succ m ih =>
      intro s0 c1 j hc1 hj
      cases j with
      | zero =>
        simpa using buildCol1_step_bits ks m s0 c1 hc1
      | succ j' =>
        dsimp only [buildCol1]
        have hpow : 2 ^ (2 * (s0 + 1)) = 4 * 2 ^ (2 * s0) := by
          rw [show 2 * (s0 + 1) = 2 * s0 + 2 by omega, Nat.pow_add]; omega
        have hnc : (if ks s0 then c1 + 2 ^ (2 * s0) else c1 + 2 ^ (2 * s0) + 2 * 2 ^ (2 * s0)) < 2 ^ (2 * (s0 + 1)) := by
          cases ks s0 <;> simp <;> omega
        simpa [show s0 + 1 + j' = s0 + (j' + 1) by omega] using ih (s0 + 1) _ j' hnc (by omega)
  intro s hs
  simpa using gen M 0 0 s (by decide) hs

private theorem dfsSIMD_hits_path (stepFn : Nat → Bool → Nat) (ks : Nat → Bool)
    {stride cap lowFull guardFull wL totT : Nat}
    (hcap : 1 ≤ cap)
    (hmasks : checkMasksLoop stride lowFull guardFull (stride * cap) = true)
    (htot : 1 ≤ totT) (hS : totT + 2 ≤ stride) :
    ∀ m s q c1 st,
      s + m = totT / 2 → 2 * (s + m) = totT →
      c1 < 2 ^ (2 * s) →
      dfaAccepts stepFn q (streamSlice ks s m) = true →
      (∀ k, wL < k → k ≤ totT → (sideCol (buildCol1 ks m s c1) k).testBit 0 = false) →
      StateBounded cap st →
      Tainted stride cap (buildCol1 ks m s c1)
        (dfsSIMD stepFn stride cap (2 ^ stride) lowFull guardFull wL totT m q (2 ^ (2 * s)) c1 st)
  | 0, s, q, c1, st, _, h2, hc1, hacc, hw_dead, hb => by
    cases q with
    | zero => simp [dfaAccepts] at hacc
    | succ _ =>
      dsimp only [dfsSIMD, buildCol1] at hw_dead ⊢
      have hw_lt : c1 < 2 ^ totT := by rw [← h2, Nat.add_zero]; exact hc1
      cases st with
      | none => exact Or.inl rfl
      | some _ => exact addLeafSIMD_intro_tainted hmasks htot hS hw_lt hw_dead hb
  | m + 1, s, q, c1, st, _, h2, hc1, hacc, hw_dead, hb => by
    cases q with
    | zero => simp [dfaAccepts] at hacc
    | succ q' =>
      cases st with
      | none => exact Or.inl rfl
      | some p =>
        dsimp only [streamSlice, dfaAccepts] at hacc
        dsimp only [dfsSIMD, buildCol1] at hw_dead ⊢
        let twoPow := 2 ^ (2 * s)
        have hpow2 : 2 * (2 * twoPow) = 2 ^ (2 * (s + 1)) := by
          dsimp only [twoPow]
          rw [show 2 * (s + 1) = 2 * s + 2 by omega, Nat.pow_add]; omega
        have hpow_m : (2 * (2 * twoPow)) * 2 ^ (2 * m) = 2 ^ totT := by
          rw [hpow2, ← Nat.pow_add, show 2 * (s + 1) + 2 * m = totT by omega]
        cases hks : ks s with
        | false =>
          rw [hks] at hacc hw_dead
          simp only [Bool.false_eq_true, ↓reduceIte] at hw_dead ⊢
          let w := buildCol1 ks m (s + 1) (c1 + twoPow + 2 * twoPow)
          have hnc : c1 + twoPow + 2 * twoPow < 2 ^ (2 * (s + 1)) := by omega
          have hw_lt : w < 2 ^ totT := by
            simpa [show 2 * (s + 1 + m) = totT by omega] using buildCol1_lt ks m (s + 1) _ hnc
          have ht1 : Tainted stride cap w
              (dfsSIMD stepFn stride cap (2 ^ stride) lowFull guardFull wL totT m
                (stepFn (q' + 1) false) (2 * (2 * twoPow)) (c1 + twoPow + 2 * twoPow) (some p)) := by
            rw [hpow2]
            exact dfsSIMD_hits_path stepFn ks hcap hmasks htot hS m (s + 1) (stepFn (q' + 1) false)
              (c1 + twoPow + 2 * twoPow) (some p) (by omega) (by omega) hnc hacc hw_dead hb
          exact dfsSIMD_preserves_tainted stepFn hmasks htot hS hw_lt hw_dead m
            (stepFn (q' + 1) true) (2 * (2 * twoPow)) (c1 + twoPow) _ hpow_m (by omega) ht1
        | true =>
          rw [hks] at hacc hw_dead
          simp only [↓reduceIte] at hw_dead ⊢
          have hb1 := dfsSIMD_bounded stepFn (lowFull := lowFull) (guardFull := guardFull) (wL := wL)
            hcap m (stepFn (q' + 1) false) (2 * (2 * twoPow))
            (c1 + twoPow + 2 * twoPow) (some p) hpow_m (by omega) hS hb
          have hnc : c1 + twoPow < 2 ^ (2 * (s + 1)) := by omega
          rw [hpow2] at hb1 ⊢
          exact dfsSIMD_hits_path stepFn ks hcap hmasks htot hS m (s + 1) (stepFn (q' + 1) true)
            (c1 + twoPow) _ (by omega) (by omega) hnc hacc hw_dead hb1

/-- **General Bit-Parallel Sideways Mortality Theorem (`simd_sideways_no_finSupp_of_dfa`):**
for any 1-indexed DFA `stepFn`, stride `stride`, batch capacity `cap ≥ 1`, width `wL`, and horizon
`M ≥ 1` (`2 * M + 2 ≤ stride`), if `checkMasksLoop` and `runAllDie` return `true`, then no start
`L` supported on `1 .. wL` satisfies `zrow L (2 * s) 1 = true` (`s < M`) while having its first `M`
negated odd-tick readings accepted by `stepFn` from state `1`. -/
theorem simd_sideways_no_finSupp_of_dfa
    (stepFn : Nat → Bool → Nat) (stride cap lowFull guardFull wL M : Nat)
    (hcap : 1 ≤ cap) (hM : 1 ≤ M) (hS : 2 * M + 2 ≤ stride)
    (hmasks : checkMasksLoop stride lowFull guardFull (stride * cap) = true)
    (hdie : runAllDie stepFn stride cap lowFull guardFull wL (2 * M) M = true) :
    ∀ L : Nat → Bool, (∀ k, wL < k → L k = false) →
      ¬ ((∀ s, s < M → zrow L (2 * s) 1 = true) ∧
         dfaAccepts stepFn 1 (streamSlice (fun s => !zrow L (2 * s + 1) 1) 0 M) = true) := by
  intro L hfin ⟨hX, hacc⟩
  let ks : Nat → Bool := fun s => !zrow L (2 * s + 1) 1
  let w := buildCol1 ks M 0 0
  have hw_lt : w < 2 ^ (2 * M) := by
    simpa using buildCol1_lt ks M 0 0 (by decide)
  have hc1_eq : ∀ t, t < 2 * M → w.testBit t = zrow L t 1 := by
    intro t ht
    rcases Nat.mod_two_eq_zero_or_one t with hev | hodd
    · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
      have hs : s < M := by omega
      rw [(buildCol1_all_bits ks M s hs).1, hX s hs]
    · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
      have hs : s < M := by omega
      rw [(buildCol1_all_bits ks M s hs).2]
      dsimp only [ks]
      rw [Bool.not_not]
  have hw_dead : ∀ k, wL < k → k ≤ 2 * M → (sideCol w k).testBit 0 = false := by
    intro k hk_gt hk_le
    exact (sideCol_zero_eq_init L w (2 * M) hc1_eq (by omega) hk_le).trans (hfin k hk_gt)
  have hinit_b : StateBounded cap (some (0, 0)) := by dsimp [StateBounded]; omega
  have ht := dfsSIMD_hits_path stepFn ks hcap hmasks (by omega) hS M 0 1 0 (some (0, 0))
    (by omega) (by omega) (by decide) hacc hw_dead hinit_b
  unfold runAllDie at hdie
  simp only [Nat.mul_zero, Nat.pow_zero] at ht
  rcases ht with hnone | ⟨cnt, packed, j, hsome, hcnt, hj, hlane⟩
  · rw [hnone] at hdie; exact Bool.noConfusion hdie
  · rw [hsome] at hdie; dsimp only at hdie
    have hf := flushSIMD_false_of_lane hmasks (by omega) hS (Nat.le_of_lt hcnt) hj hw_lt hlane hw_dead
    rw [hf] at hdie; exact Bool.noConfusion hdie

/-- **Mask-Free Corollary (`simd_sideways_no_finSupp_mkMasks`):** applies
`simd_sideways_no_finSupp_of_dfa` directly with `mkLowMask (2 * M + 2) cap` and
`mkGuardMask (2 * M + 2) cap`, requiring no external mask check. -/
theorem simd_sideways_no_finSupp_mkMasks
    (stepFn : Nat → Bool → Nat) (cap wL M : Nat)
    (hcap : 1 ≤ cap) (hM : 1 ≤ M)
    (hdie : runAllDie stepFn (2 * M + 2) cap
      (mkLowMask (2 * M + 2) cap) (mkGuardMask (2 * M + 2) cap) wL (2 * M) M = true) :
    ∀ L : Nat → Bool, (∀ k, wL < k → L k = false) →
      ¬ ((∀ s, s < M → zrow L (2 * s) 1 = true) ∧
         dfaAccepts stepFn 1 (streamSlice (fun s => !zrow L (2 * s + 1) 1) 0 M) = true) :=
  simd_sideways_no_finSupp_of_dfa stepFn (2 * M + 2) cap
    (mkLowMask (2 * M + 2) cap) (mkGuardMask (2 * M + 2) cap) wL M
    hcap hM (Nat.le_refl _) (checkMasksLoop_mkMasks (by omega) cap) hdie

/-- **Coupled `Psi R` Width Lower-Bound Corollary (`psi_not_finSupp_le_of_dfa`):** for any DFA
`stepFn`, width `wL`, horizon `M`, and right half `R` whose first `M` odd-tick column-1 readings
`u R` are accepted by `stepFn`, `runAllDie = true` implies `Psi R` is not supported on `1 .. wL`. -/
theorem psi_not_finSupp_le_of_dfa
    (stepFn : Nat → Bool → Nat) (stride cap lowFull guardFull wL M : Nat)
    (hcap : 1 ≤ cap) (hM : 1 ≤ M) (hS : 2 * M + 2 ≤ stride)
    (hmasks : checkMasksLoop stride lowFull guardFull (stride * cap) = true)
    (hdie : runAllDie stepFn stride cap lowFull guardFull wL (2 * M) M = true)
    (R : Nat → Bool)
    (hu : dfaAccepts stepFn 1 (streamSlice (u R) 0 M) = true) :
    ¬ ∀ k, wL < k → Psi R k = false := by
  intro hfin
  have hX : ∀ s, s < M → zrow (Psi R) (2 * s) 1 = true := fun s _ => Psi_inX R s
  have hfree : (fun s => !zrow (Psi R) (2 * s + 1) 1) = u R := by
    funext s; rw [Psi_free R s, Bool.not_not]; rfl
  rw [← hfree] at hu
  exact simd_sideways_no_finSupp_of_dfa stepFn stride cap lowFull guardFull wL M
    hcap hM hS hmasks hdie (Psi R) hfin ⟨hX, hu⟩

end Rule30SidewaysColumns
end Ruliology.CellularAutomata
