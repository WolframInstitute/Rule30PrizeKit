module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30DrivenLeftWeightEscape
public import Ruliology.CellularAutomata.Rule30PeriodTwoQuintupleExclusions

/-!
# Rule 30: sideways pair-automaton ceilings for periodic gate clocks

Extends `(rotR, perStep)` from `Rule30PeriodTwoQuintupleExclusions` (`c = false`) to arbitrary
`q`-periodic boundary drivers `c` and `q`-periodic column-`-1` targets `τ`, building on
`Rule30PeriodTwoLadder`, `Rule30DrivenLeft` (`no_periodic_column_of_bounded`),
`Rule30ZeroBoundary`, and `Rule30DrivenLeftWeightEscape` (`seedOfSeq`).

1. Sideways `q`-bit pair-automaton and all-phase 2-adic seed conjugation: `iterPairStep`,
   `iterPairStep_add`, `iterPairStep_zero_eq_perPair`, `colSeq_step`, and
   `iterPairStep_snd_testBit_eq_seedOfSeq` (`φ < q`, `k < W`).
2. Spatial preperiodicity: `periodic_target_inverse_seed_eventuallyPeriodic` proves `∃ pre per`,
   `0 < per`, `pre + per ≤ 4 ^ q` by pigeonhole on `4 ^ q` state pairs.
3. Bit-parallel orbit ceiling checker (`checkPairOrbitMaskCeiling`, `checkPairOrbitPhaseCeiling`,
   `checkPairOrbitAllCeiling`, `phaseMaskAligned_testBit`; `maxZ ≤ 31`): proves
   `checkPairOrbitMaskCeiling_sound`, `all_horizon_first_disagreement_of_pairOrbitMask_ceiling`,
   `all_horizon_first_disagreement_of_pairOrbit_ceiling`, and exclusion corollaries for `X < 2 ^ W`,
   `s` vanishing below `-W`, and `Rule30ZeroBoundary.zrow`.
4. Universal `t < W + 4 ^ q` disagreement deadline and single `targetW011Gap8` worked example:
   * `iterPairStep_white_all_of_window_four_pow`: if bit `φ` of `(iterPairStep q k st₀).2` is
     `false` across `W ≤ k < W + 4 ^ q`, then it is `false` for all `k ≥ W`.
   * `periodic_target_disagreement_lt_add_four_pow`: for `q > 0`, `q`-periodic `(c, τ)` not both
     white, any `φ W`, and any `s` vanishing below `-W`, there exists `t < W + 4 ^ q` with
     `Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ)` (plus `tr` and `zrow` corollaries).
   * Worked example (`decide +kernel`): `targetW011Gap8` (`q = 24`, `drv011`, `pre = 1508`,
     `per = 14985`, `maxZ = 16`, all `24` phases), sharpening `t < W + 4 ^ 24` to `t ≤ W + 16`
     (`w011_gap8_all_horizon_breakdown`, `w011_gap8_no_finSupp_match`).

No link to `fits3`, `GapOK`, or a right half; aperiodic gate streams are not addressed. Core Lean;
only `targetW011Gap8` uses `decide +kernel`. `Q01`, `Q01Gap`, `Left001`, `Left011`, and the Rule 30
Prize problems remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30SidewaysPairCeilings

open Rule30ZeroBoundary Rule30PeriodTwoLadder Rule30DrivenLeftWeightEscape
open Rule30PeriodTwoQuintupleExclusions (rotR perStep perPair)

/-! ### Section 1: Sideways `q`-bit pair-automaton and 2-adic seed conjugation -/

private theorem rotR_lt {q x : Nat} (hq : 0 < q) (hx : x < 2 ^ q) : rotR q x < 2 ^ q := by
  unfold rotR
  have h1 : x >>> 1 < 2 ^ q := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have h2 : (if x.testBit 0 then 1 <<< (q - 1) else 0) < 2 ^ q := by
    cases x.testBit 0 with
    | false => exact Nat.two_pow_pos q
    | true =>
      simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.or_lt_two_pow h1 h2

private theorem testBit_rotR {q x φ : Nat} (hq : 0 < q) (hx : x < 2 ^ q) (hφ : φ < q) :
    (rotR q x).testBit φ = x.testBit ((φ + 1) % q) := by
  unfold rotR
  change ((x >>> 1) ||| (if x.testBit 0 then 1 <<< (q - 1) else 0)).testBit φ = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]
  by_cases hlt : φ + 1 < q
  · have hmod : (φ + 1) % q = φ + 1 := Nat.mod_eq_of_lt hlt
    have hhi : (if x.testBit 0 then 1 <<< (q - 1) else 0).testBit φ = false := by
      cases x.testBit 0 with
      | false => simp
      | true =>
        simp only [↓reduceIte, Nat.testBit_shiftLeft]
        have hge : ¬ (q - 1 ≤ φ) := by omega
        simp [hge]
    rw [hmod, show 1 + φ = φ + 1 by omega, hhi, Bool.or_false]
  · have hφq : φ = q - 1 := by omega
    have hmod : (φ + 1) % q = 0 := by
      rw [show φ + 1 = q by omega, Nat.mod_self]
    have hhi : x.testBit (1 + φ) = false := by
      apply Nat.testBit_lt_two_pow
      rw [show 1 + φ = q by omega]
      exact hx
    rw [hmod, hhi, Bool.false_or]
    cases x.testBit 0 with
    | false => simp
    | true =>
      simp only [↓reduceIte, Nat.testBit_shiftLeft]
      have hge : q - 1 ≤ φ := by omega
      have hsub : φ - (q - 1) = 0 := by omega
      simp [hge, hsub]

/-- Tail-recursive `k`-step iterate of `Rule30PeriodTwoQuintupleExclusions.perStep q`. -/
def iterPairStep (q : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | k + 1, st => iterPairStep q k (perStep q st)

private theorem iterPairStep_succ (q : Nat) :
    ∀ (k : Nat) (st : Nat × Nat), iterPairStep q (k + 1) st = perStep q (iterPairStep q k st)
  | 0, _ => rfl
  | k + 1, st => iterPairStep_succ q k (perStep q st)

theorem iterPairStep_add (q : Nat) :
    ∀ (m n : Nat) (st : Nat × Nat),
      iterPairStep q (m + n) st = iterPairStep q n (iterPairStep q m st)
  | 0, n, st => by simp [iterPairStep]
  | m + 1, n, st => by
    rw [Nat.succ_add, iterPairStep, iterPairStep, iterPairStep_add q m n (perStep q st)]

/-- Specializing `iterPairStep` to the white driver `c = false` (`0`) recovers
`Rule30PeriodTwoQuintupleExclusions.perPair`. -/
theorem iterPairStep_zero_eq_perPair (q c0 k : Nat) :
    iterPairStep q (k + 1) (0, c0) = perPair q c0 k := by
  induction k with
  | zero =>
    simp [iterPairStep, perPair, perStep]
  | succ k ih =>
    rw [iterPairStep_succ, ih]
    rfl

private theorem perStep_lt {q : Nat} (hq : 0 < q) {st : Nat × Nat}
    (h1 : st.1 < 2 ^ q) (h2 : st.2 < 2 ^ q) :
    (perStep q st).1 < 2 ^ q ∧ (perStep q st).2 < 2 ^ q := by
  refine ⟨h2, ?_⟩
  exact Nat.xor_lt_two_pow (rotR_lt hq h2) (Nat.or_lt_two_pow h2 h1)

private theorem iterPairStep_lt {q : Nat} (hq : 0 < q) :
    ∀ (k : Nat) {st : Nat × Nat}, st.1 < 2 ^ q → st.2 < 2 ^ q →
      (iterPairStep q k st).1 < 2 ^ q ∧ (iterPairStep q k st).2 < 2 ^ q
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | k + 1, st, h1, h2 => by
    obtain ⟨h1', h2'⟩ := perStep_lt hq h1 h2
    exact iterPairStep_lt hq k h1' h2'

/-- Sideways column sequence of `(c, X)`: column `0` is the boundary driver `c`, and column `k + 1`
is bit `k` of `Rule30PeriodTwoLadder.orb c X t`. -/
def colSeq (c : Nat → Bool) (X : Nat) : Nat → Nat → Bool
  | 0, t => c t
  | k + 1, t => (orb c X t).testBit k

private theorem bool_xor_cancel_right (a d : Bool) : xor (xor a d) d = a := by
  cases a <;> cases d <;> rfl

/-- Uniform sideways recurrence for every column depth `k` and time `t`, derived from
`Rule30PeriodTwoLadder.testBit_L`. -/
theorem colSeq_step (c : Nat → Bool) (X : Nat) (k t : Nat) :
    colSeq c X (k + 2) t =
      xor (colSeq c X (k + 1) (t + 1)) (colSeq c X (k + 1) t || colSeq c X k t) := by
  cases k with
  | zero =>
    change (orb c X t).testBit 1 =
      xor ((orb c X (t + 1)).testBit 0) ((orb c X t).testBit 0 || c t)
    rw [orb_succ, testBit_L]
    simp only [rn, bool_xor_cancel_right]
  | succ m =>
    change (orb c X t).testBit (m + 2) =
      xor ((orb c X (t + 1)).testBit (m + 1))
        ((orb c X t).testBit (m + 1) || (orb c X t).testBit m)
    rw [orb_succ, testBit_L]
    simp only [rn, bool_xor_cancel_right]

private theorem periodic_mod {q : Nat} (hq : 0 < q) {f : Nat → Bool}
    (hf : ∀ t, f (t + q) = f t) : ∀ t, f t = f (t % q) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hlt : t < q
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : t = (t - q) + q := by omega
      have hmod : (t - q) % q = t % q := by
        conv => rhs; rw [hsub, Nat.add_mod_right]
      conv => lhs; rw [hsub]
      rw [hf (t - q), ih (t - q) (by omega), hmod]

/-- Simultaneous all-phase conjugation between `iterPairStep` and `colSeq` on the `k + 1`-step
reconstructed seed. -/
private theorem colSeq_seedOfSeq_eq_iterPairStep
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (k φ : Nat) :
    let cφ := fun t => c (t + φ)
    let τφ := fun t => τ (t + φ)
    let X := seedOfSeq cφ (k + 1) τφ
    let st₀ := (enc c q, enc τ q)
    ∀ m t, m + t ≤ k →
      colSeq cφ X m t = ((iterPairStep q m st₀).1).testBit ((φ + t) % q) ∧
      colSeq cφ X (m + 1) t = ((iterPairStep q m st₀).2).testBit ((φ + t) % q) := by
  intro cφ τφ X st₀ m
  induction m with
  | zero =>
    intro t ht
    have hmodlt : (φ + t) % q < q := Nat.mod_lt _ hq
    refine ⟨?_, ?_⟩
    · change c (t + φ) = (enc c q).testBit ((φ + t) % q)
      rw [testBit_enc, show t + φ = φ + t by omega, periodic_mod hq hc (φ + t)]
      simp [hmodlt]
    · change (orb cφ X t).testBit 0 = (enc τ q).testBit ((φ + t) % q)
      change tr cφ X t = (enc τ q).testBit ((φ + t) % q)
      rw [tr_seedOfSeq cφ (k + 1) τφ t (by omega)]
      change τ (t + φ) = (enc τ q).testBit ((φ + t) % q)
      rw [testBit_enc, show t + φ = φ + t by omega, periodic_mod hq hτ (φ + t)]
      simp [hmodlt]
  | succ m ih =>
    intro t ht
    obtain ⟨h0, h1⟩ := ih t (by omega)
    obtain ⟨_, h1next⟩ := ih (t + 1) (by omega)
    have hlt := iterPairStep_lt hq m (st := st₀) (enc_lt c q) (enc_lt τ q)
    have hmodlt : (φ + t) % q < q := Nat.mod_lt _ hq
    have hmod_step : ((φ + t) % q + 1) % q = (φ + (t + 1)) % q := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.add_mod,
        show φ + t + 1 = φ + (t + 1) by omega]
    rw [iterPairStep_succ]
    refine ⟨h1, ?_⟩
    rw [colSeq_step, h1next, h1, h0]
    change xor ((iterPairStep q m st₀).2.testBit ((φ + (t + 1)) % q))
        ((iterPairStep q m st₀).2.testBit ((φ + t) % q) ||
          (iterPairStep q m st₀).1.testBit ((φ + t) % q)) =
      (rotR q (iterPairStep q m st₀).2 ^^^
        ((iterPairStep q m st₀).2 ||| (iterPairStep q m st₀).1)).testBit ((φ + t) % q)
    rw [Nat.testBit_xor, Nat.testBit_or, testBit_rotR hq hlt.2 hmodlt, hmod_step]

/-- Simultaneous all-phase conjugation between the `q`-bit sideways pair-automaton and the
reconstructed 2-adic inverse seed `seedOfSeq`. -/
theorem iterPairStep_snd_testBit_eq_seedOfSeq
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (k φ W : Nat) (hφ : φ < q) (hW : k < W) :
    ((iterPairStep q k (enc c q, enc τ q)).2).testBit φ =
      (seedOfSeq (fun t => c (t + φ)) W (fun t => τ (t + φ))).testBit k := by
  have h0 := (colSeq_seedOfSeq_eq_iterPairStep q hq c τ hc hτ k φ k 0 (by omega)).2
  change (orb (fun t => c (t + φ))
      (seedOfSeq (fun t => c (t + φ)) (k + 1) (fun t => τ (t + φ))) 0).testBit k =
    ((iterPairStep q k (enc c q, enc τ q)).2).testBit ((φ + 0) % q) at h0
  simp only [orb, Nat.add_zero, Nat.mod_eq_of_lt hφ] at h0
  rw [← h0]
  have hpre := seedOfSeq_prefix_consistent (fun t => c (t + φ)) (k + 1) (W - (k + 1))
    (fun t => τ (t + φ))
  rw [show k + 1 + (W - (k + 1)) = W by omega] at hpre
  rw [← hpre, Nat.testBit_mod_two_pow]
  have hlt : k < k + 1 := by omega
  simp [hlt]

/-! ### Section 2: Spatial preperiodicity -/

private theorem nat_pigeonhole :
    ∀ (N : Nat) (f : Nat → Nat), (∀ i, i ≤ N → f i < N) →
      ∃ i j, i < j ∧ j ≤ N ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | N + 1, f, hf => by
    by_cases hex : ∃ i, i ≤ N ∧ f i = f (N + 1)
    · obtain ⟨i, hi, heq⟩ := hex
      exact ⟨i, N + 1, by omega, Nat.le_refl _, heq⟩
    · have hne : ∀ i, i ≤ N → f i ≠ f (N + 1) := by
        intro i hi heq
        exact hex ⟨i, hi, heq⟩
      let g : Nat → Nat := fun i => if f i < f (N + 1) then f i else f i - 1
      have hg : ∀ i, i ≤ N → g i < N := by
        intro i hi
        have hfi := hf i (by omega)
        have hfn := hf (N + 1) (Nat.le_refl _)
        have hneq := hne i hi
        dsimp only [g]
        split <;> omega
      obtain ⟨i, j, hij, hj, hgeq⟩ := nat_pigeonhole N g hg
      have hni := hne i (by omega)
      have hnj := hne j hj
      dsimp only [g] at hgeq
      refine ⟨i, j, hij, by omega, ?_⟩
      by_cases h1 : f i < f (N + 1) <;> by_cases h2 : f j < f (N + 1) <;>
        simp [h1, h2] at hgeq <;> omega

private theorem pair_encode_inj {B a₁ b₁ a₂ b₂ : Nat} (hb₁ : b₁ < B) (hb₂ : b₂ < B)
    (heq : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hB : 0 < B := by omega
  have hmod : (a₁ * B + b₁) % B = (a₂ * B + b₂) % B := congrArg (· % B) heq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hmod
  subst hmod
  have hmul : a₁ * B = a₂ * B := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hB hmul, rfl⟩

private theorem iterPairStep_eventuallyPeriodic
    (q : Nat) (hq : 0 < q) (st₀ : Nat × Nat)
    (h1 : st₀.1 < 2 ^ q) (h2 : st₀.2 < 2 ^ q) :
    ∃ pre per : Nat, 0 < per ∧ pre + per ≤ 4 ^ q ∧
      ∀ k, pre ≤ k → iterPairStep q (k + per) st₀ = iterPairStep q k st₀ := by
  let B := 2 ^ q
  have hpow : B * B = 4 ^ q := by
    dsimp only [B]
    rw [← Nat.mul_pow]
  let code : Nat → Nat := fun k =>
    let st := iterPairStep q k st₀
    st.1 * B + st.2
  have hcode_lt : ∀ k, k ≤ 4 ^ q → code k < 4 ^ q := by
    intro k _
    have hlt := iterPairStep_lt hq k (st := st₀) h1 h2
    dsimp only [code]
    rw [← hpow]
    have h1' : (iterPairStep q k st₀).1 + 1 ≤ B := hlt.1
    have h2' : (iterPairStep q k st₀).1 * B + B ≤ B * B := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right B h1'
    omega
  obtain ⟨pre, j, hlt_ij, hj_le, heq⟩ := nat_pigeonhole (4 ^ q) code hcode_lt
  have hlt_pre := iterPairStep_lt hq pre (st := st₀) h1 h2
  have hlt_j := iterPairStep_lt hq j (st := st₀) h1 h2
  obtain ⟨ha, hb⟩ := pair_encode_inj hlt_pre.2 hlt_j.2 heq
  have hst_eq : iterPairStep q j st₀ = iterPairStep q pre st₀ := by
    cases h1' : iterPairStep q pre st₀
    cases h2' : iterPairStep q j st₀
    rw [h1', h2'] at ha hb
    simp_all
  let per := j - pre
  have hper_pos : 0 < per := by omega
  refine ⟨pre, per, hper_pos, by omega, ?_⟩
  intro k hk
  rw [show k + per = j + (k - pre) by omega, iterPairStep_add, hst_eq, ← iterPairStep_add,
    show pre + (k - pre) = k by omega]

/-- Every periodic pair-automaton orbit enters a cycle of length `per > 0` with
`pre + per ≤ 4 ^ q`, making the inverse 2-adic seed spatially eventually periodic at every phase. -/
theorem periodic_target_inverse_seed_eventuallyPeriodic
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t) :
    ∃ pre per : Nat, 0 < per ∧ pre + per ≤ 4 ^ q ∧
      (∀ k, pre ≤ k →
        iterPairStep q (k + per) (enc c q, enc τ q) =
          iterPairStep q k (enc c q, enc τ q)) ∧
      (∀ φ, φ < q → ∀ k, pre ≤ k →
        (seedOfSeq (fun t => c (t + φ)) (k + per + 1) (fun t => τ (t + φ))).testBit (k + per) =
          (seedOfSeq (fun t => c (t + φ)) (k + 1) (fun t => τ (t + φ))).testBit k) := by
  obtain ⟨pre, per, hper_pos, hbound, hstep_per⟩ :=
    iterPairStep_eventuallyPeriodic q hq (enc c q, enc τ q) (enc_lt c q) (enc_lt τ q)
  refine ⟨pre, per, hper_pos, hbound, hstep_per, ?_⟩
  intro φ hφ k hk
  rw [← iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc hτ (k + per) φ (k + per + 1) hφ (by omega),
    ← iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc hτ k φ (k + 1) hφ (by omega),
    hstep_per k hk]

/-! ### Section 3: Bit-parallel orbit ceiling checker and all-horizon (`∀ W`) breakdown -/

/-- State of the single-pass 5-bit bit-parallel zero-run orbit scanner (`maxZ ≤ 31`). -/
structure OrbitScanState where
  a : Nat
  b : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat

/-- One step of the bit-parallel zero-run scanner across all phases in `phaseMask`.
Returns `none` if any masked phase reaches `maxZ + 1` consecutive `false` bits. -/
def scanStep (q phaseMask i0 i1 i2 i3 i4 : Nat) (s : OrbitScanState) : Option OrbitScanState :=
  let nz := s.b &&& phaseMask
  let z := phaseMask ^^^ nz
  let k1 := z &&& s.c0
  let k2 := k1 &&& s.c1
  let k3 := k2 &&& s.c2
  let k4 := k3 &&& s.c3
  let k5 := k4 &&& s.c4
  if k5 != 0 then none
  else
    let nextB := Nat.xor (rotR q s.b) (Nat.lor s.b s.a)
    let c0' := (z &&& (z ^^^ s.c0)) ||| (nz &&& i0)
    let c1' := (z &&& (s.c1 ^^^ k1)) ||| (nz &&& i1)
    let c2' := (z &&& (s.c2 ^^^ k2)) ||| (nz &&& i2)
    let c3' := (z &&& (s.c3 ^^^ k3)) ||| (nz &&& i3)
    let c4' := (z &&& (s.c4 ^^^ k4)) ||| (nz &&& i4)
    some ⟨s.b, nextB, c0', c1', c2', c3', c4'⟩

/-- Tail-recursive `n`-step iterate of `scanStep`. -/
def scanLoop (q phaseMask i0 i1 i2 i3 i4 : Nat) : Nat → OrbitScanState → Option OrbitScanState
  | 0, s => some s
  | n + 1, s =>
    match scanStep q phaseMask i0 i1 i2 i3 i4 s with
    | none => none
    | some s' => scanLoop q phaseMask i0 i1 i2 i3 i4 n s'

/-- Phase mask with bit `φ` set iff `φ < q` and `φ % baseP = 0` (`baseP > 0`). -/
def phaseMaskAligned (baseP : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => phaseMaskAligned baseP q ||| (if baseP != 0 && q % baseP == 0 then 2 ^ q else 0)

theorem phaseMaskAligned_testBit (baseP : Nat) :
    ∀ (q φ : Nat),
      (phaseMaskAligned baseP q).testBit φ =
        (decide (φ < q) && (baseP != 0 && φ % baseP == 0))
  | 0, _ => by simp [phaseMaskAligned]
  | q + 1, φ => by
    unfold phaseMaskAligned
    rw [Nat.testBit_or, phaseMaskAligned_testBit baseP q φ]
    by_cases hlt : φ < q
    · have hne : q ≠ φ := by omega
      have hlt' : φ < q + 1 := by omega
      cases hcond : (baseP != 0 && q % baseP == 0) <;> simp [hlt, hlt', hne]
    · by_cases heq : φ = q
      · subst heq
        cases hcond : (baseP != 0 && φ % baseP == 0) <;> simp
      · have hgt : ¬ φ < q + 1 := by omega
        have hne : q ≠ φ := by omega
        cases hcond : (baseP != 0 && q % baseP == 0) <;> simp [hlt, hgt, hne]

/-- Bit-parallel orbit cycle and zero-run ceiling checker for all phases in `phaseMask`
(`maxZ ≤ 31`). Runs a single `pre + per + maxZ`-step tail-recursive pass. -/
def checkPairOrbitMaskCeiling (q phaseMask drvMask tgtMask pre per maxZ : Nat) : Bool :=
  if !(0 < q && 0 < per && maxZ ≤ 31 && drvMask < 2 ^ q && tgtMask < 2 ^ q) then false
  else
    let init := 31 - maxZ
    let i0 := if init.testBit 0 then phaseMask else 0
    let i1 := if init.testBit 1 then phaseMask else 0
    let i2 := if init.testBit 2 then phaseMask else 0
    let i3 := if init.testBit 3 then phaseMask else 0
    let i4 := if init.testBit 4 then phaseMask else 0
    let s0 : OrbitScanState := ⟨drvMask, tgtMask, i0, i1, i2, i3, i4⟩
    match scanLoop q phaseMask i0 i1 i2 i3 i4 pre s0 with
    | none => false
    | some s1 =>
      match scanLoop q phaseMask i0 i1 i2 i3 i4 per s1 with
      | none => false
      | some s2 =>
        if s1.a != s2.a || s1.b != s2.b then false
        else (scanLoop q phaseMask i0 i1 i2 i3 i4 maxZ s2).isSome

/-- Single-phase wrapper for `checkPairOrbitMaskCeiling`. -/
def checkPairOrbitPhaseCeiling (q drvMask tgtMask pre per φ maxZ : Nat) : Bool :=
  decide (φ < q) && checkPairOrbitMaskCeiling q (2 ^ φ) drvMask tgtMask pre per maxZ

/-- All-phases (`φ < q`) wrapper for `checkPairOrbitMaskCeiling`. -/
def checkPairOrbitAllCeiling (q drvMask tgtMask pre per maxZ : Nat) : Bool :=
  checkPairOrbitMaskCeiling q (phaseMaskAligned 1 q) drvMask tgtMask pre per maxZ

private def val5Bits (b0 b1 b2 b3 b4 : Bool) : Nat :=
  (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
    8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0)

private def val5 (s : OrbitScanState) (φ : Nat) : Nat :=
  val5Bits (s.c0.testBit φ) (s.c1.testBit φ) (s.c2.testBit φ) (s.c3.testBit φ) (s.c4.testBit φ)

private theorem val5Bits_eq_of_lt_32 {n : Nat} (hn : n < 32) :
    val5Bits (n.testBit 0) (n.testBit 1) (n.testBit 2) (n.testBit 3) (n.testBit 4) = n := by
  have hdec : ∀ m : Nat, m < 32 →
      val5Bits (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4) = m := by
    decide
  exact hdec n hn

private theorem val5Bits_step_false (b0 b1 b2 b3 b4 : Bool) :
    (b0 && b1 && b2 && b3 && b4) = false →
    val5Bits (!b0) (xor b1 b0) (xor b2 (b0 && b1)) (xor b3 (b0 && b1 && b2))
        (xor b4 (b0 && b1 && b2 && b3)) =
      val5Bits b0 b1 b2 b3 b4 + 1 ∧ val5Bits b0 b1 b2 b3 b4 < 31 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem scanStep_pair_and_val5
    (q phaseMask init φ : Nat) (hinit : init < 32) (hφm : phaseMask.testBit φ = true)
    (s s' : OrbitScanState)
    (hstep : scanStep q phaseMask
      (if init.testBit 0 then phaseMask else 0)
      (if init.testBit 1 then phaseMask else 0)
      (if init.testBit 2 then phaseMask else 0)
      (if init.testBit 3 then phaseMask else 0)
      (if init.testBit 4 then phaseMask else 0) s = some s') :
    (s'.a, s'.b) = perStep q (s.a, s.b) ∧
    (if s.b.testBit φ then val5 s' φ = init
     else val5 s' φ = val5 s φ + 1 ∧ val5 s φ < 31) := by
  unfold scanStep at hstep
  dsimp only at hstep
  split at hstep
  · cases hstep
  · rename_i hk5
    have hk5zero :
        (((phaseMask ^^^ (s.b &&& phaseMask)) &&& s.c0 &&& s.c1 &&& s.c2 &&& s.c3 &&& s.c4)) = 0 := by
      by_cases hzero :
          (((phaseMask ^^^ (s.b &&& phaseMask)) &&& s.c0 &&& s.c1 &&& s.c2 &&& s.c3 &&& s.c4)) = 0
      · exact hzero
      · exact False.elim (hk5 (bne_iff_ne.mpr hzero))
    injection hstep with hs'
    subst hs'
    refine ⟨rfl, ?_⟩
    have hi : ∀ j, (if init.testBit j then phaseMask else 0).testBit φ = init.testBit j := by
      intro j
      cases init.testBit j <;> simp [hφm]
    cases hb : s.b.testBit φ with
    | true =>
      simp only [ite_true]
      unfold val5
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hφm, hb, hi]
      simpa using val5Bits_eq_of_lt_32 hinit
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hk5bit :
          ((((phaseMask ^^^ (s.b &&& phaseMask)) &&& s.c0 &&& s.c1 &&& s.c2 &&& s.c3 &&& s.c4)).testBit φ) =
            false := by
        rw [hk5zero]; simp
      simp only [Nat.testBit_and, Nat.testBit_xor, hφm, hb, Bool.false_and,
        Bool.xor_false, Bool.true_and] at hk5bit
      have hinc := val5Bits_step_false (s.c0.testBit φ) (s.c1.testBit φ) (s.c2.testBit φ)
        (s.c3.testBit φ) (s.c4.testBit φ) (by simpa [Bool.and_assoc] using hk5bit)
      unfold val5
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hφm, hb, Bool.and_true,
        Bool.false_and, Bool.xor_false, Bool.true_and, Bool.or_false, Bool.true_xor]
      simpa [Bool.and_assoc] using hinc

private theorem scanLoop_pair (q phaseMask i0 i1 i2 i3 i4 : Nat) :
    ∀ (n : Nat) (s s' : OrbitScanState),
      scanLoop q phaseMask i0 i1 i2 i3 i4 n s = some s' →
      (s'.a, s'.b) = iterPairStep q n (s.a, s.b)
  | 0, s, s', h => by
    simp only [scanLoop, Option.some.injEq] at h
    subst h; rfl
  | n + 1, s, s', h => by
    unfold scanLoop at h
    cases hst : scanStep q phaseMask i0 i1 i2 i3 i4 s with
    | none => rw [hst] at h; cases h
    | some s1 =>
      rw [hst] at h
      have hp : (s1.a, s1.b) = perStep q (s.a, s.b) := by
        unfold scanStep at hst
        dsimp only at hst
        split at hst
        · cases hst
        · injection hst with hs1; subst hs1; rfl
      rw [scanLoop_pair q phaseMask i0 i1 i2 i3 i4 n s1 s' h, hp]
      rfl

private theorem scanLoop_add (q phaseMask i0 i1 i2 i3 i4 : Nat) :
    ∀ (m n : Nat) (s s1 s2 : OrbitScanState),
      scanLoop q phaseMask i0 i1 i2 i3 i4 m s = some s1 →
      scanLoop q phaseMask i0 i1 i2 i3 i4 n s1 = some s2 →
      scanLoop q phaseMask i0 i1 i2 i3 i4 (m + n) s = some s2
  | 0, n, s, s1, s2, h1, h2 => by
    simp only [scanLoop, Option.some.injEq] at h1
    subst h1; simpa using h2
  | m + 1, n, s, s1, s2, h1, h2 => by
    unfold scanLoop at h1
    cases hst : scanStep q phaseMask i0 i1 i2 i3 i4 s with
    | none => rw [hst] at h1; cases h1
    | some sm =>
      rw [hst] at h1
      rw [Nat.succ_add, scanLoop, hst]
      exact scanLoop_add q phaseMask i0 i1 i2 i3 i4 m n sm s1 s2 h1 h2

private theorem scanLoop_split (q phaseMask i0 i1 i2 i3 i4 : Nat) :
    ∀ (m n : Nat) (s s' : OrbitScanState),
      scanLoop q phaseMask i0 i1 i2 i3 i4 (m + n) s = some s' →
      ∃ sm, scanLoop q phaseMask i0 i1 i2 i3 i4 m s = some sm ∧
        scanLoop q phaseMask i0 i1 i2 i3 i4 n sm = some s'
  | 0, n, s, s', h => ⟨s, rfl, by simpa using h⟩
  | m + 1, n, s, s', h => by
    rw [Nat.succ_add, scanLoop] at h
    cases hst : scanStep q phaseMask i0 i1 i2 i3 i4 s with
    | none => rw [hst] at h; cases h
    | some s1 =>
      rw [hst] at h
      obtain ⟨sm, hm, hn⟩ := scanLoop_split q phaseMask i0 i1 i2 i3 i4 m n s1 s' h
      exact ⟨sm, by rw [scanLoop, hst]; exact hm, hn⟩

private theorem scanLoop_val5_ge
    (q phaseMask init φ : Nat) (hinit : init < 32) (hφm : phaseMask.testBit φ = true) :
    ∀ (n : Nat) (s s' : OrbitScanState),
      init ≤ val5 s φ →
      scanLoop q phaseMask
        (if init.testBit 0 then phaseMask else 0)
        (if init.testBit 1 then phaseMask else 0)
        (if init.testBit 2 then phaseMask else 0)
        (if init.testBit 3 then phaseMask else 0)
        (if init.testBit 4 then phaseMask else 0) n s = some s' →
      init ≤ val5 s' φ
  | 0, s, s', hge, h => by
    simp only [scanLoop, Option.some.injEq] at h
    subst h; exact hge
  | n + 1, s, s', hge, h => by
    unfold scanLoop at h
    cases hst : scanStep q phaseMask
      (if init.testBit 0 then phaseMask else 0)
      (if init.testBit 1 then phaseMask else 0)
      (if init.testBit 2 then phaseMask else 0)
      (if init.testBit 3 then phaseMask else 0)
      (if init.testBit 4 then phaseMask else 0) s with
    | none => rw [hst] at h; cases h
    | some s1 =>
      rw [hst] at h
      have hstep := (scanStep_pair_and_val5 q phaseMask init φ hinit hφm s s1 hst).2
      have hge1 : init ≤ val5 s1 φ := by
        cases hb : s.b.testBit φ <;> simp [hb] at hstep <;> omega
      exact scanLoop_val5_ge q phaseMask init φ hinit hφm n s1 s' hge1 h

private theorem scanLoop_zeroRun_bound
    (q phaseMask init φ : Nat) (hinit : init < 32) (hφm : phaseMask.testBit φ = true) :
    ∀ (m : Nat) (s s' : OrbitScanState),
      scanLoop q phaseMask
        (if init.testBit 0 then phaseMask else 0)
        (if init.testBit 1 then phaseMask else 0)
        (if init.testBit 2 then phaseMask else 0)
        (if init.testBit 3 then phaseMask else 0)
        (if init.testBit 4 then phaseMask else 0) (m + 1) s = some s' →
      (∀ r, r ≤ m → ((iterPairStep q r (s.a, s.b)).2).testBit φ = false) →
      val5 s φ + m < 31
  | 0, s, s', h, hzero => by
    unfold scanLoop at h
    cases hst : scanStep q phaseMask
      (if init.testBit 0 then phaseMask else 0)
      (if init.testBit 1 then phaseMask else 0)
      (if init.testBit 2 then phaseMask else 0)
      (if init.testBit 3 then phaseMask else 0)
      (if init.testBit 4 then phaseMask else 0) s with
    | none => rw [hst] at h; cases h
    | some s1 =>
      have hstep := (scanStep_pair_and_val5 q phaseMask init φ hinit hφm s s1 hst).2
      have hb : s.b.testBit φ = false := hzero 0 (Nat.le_refl 0)
      simp [hb] at hstep
      omega
  | m + 1, s, s', h, hzero => by
    unfold scanLoop at h
    cases hst : scanStep q phaseMask
      (if init.testBit 0 then phaseMask else 0)
      (if init.testBit 1 then phaseMask else 0)
      (if init.testBit 2 then phaseMask else 0)
      (if init.testBit 3 then phaseMask else 0)
      (if init.testBit 4 then phaseMask else 0) s with
    | none => rw [hst] at h; cases h
    | some s1 =>
      rw [hst] at h
      obtain ⟨hp, hstep⟩ := scanStep_pair_and_val5 q phaseMask init φ hinit hφm s s1 hst
      have hb : s.b.testBit φ = false := hzero 0 (Nat.zero_le _)
      simp [hb] at hstep
      have hzero1 : ∀ r, r ≤ m → ((iterPairStep q r (s1.a, s1.b)).2).testBit φ = false := by
        intro r hr
        rw [hp]
        exact hzero (r + 1) (by omega)
      have hrec := scanLoop_zeroRun_bound q phaseMask init φ hinit hφm m s1 s' h hzero1
      omega

private theorem exists_first_true_le (p : Nat → Bool) :
    ∀ (M : Nat), (∃ r, r ≤ M ∧ p r = true) →
      ∃ r, r ≤ M ∧ (∀ j, j < r → p j = false) ∧ p r = true
  | 0, ⟨r, hr, hp⟩ => by
    have hr0 : r = 0 := by omega
    subst hr0
    exact ⟨0, Nat.le_refl 0, fun j hj => absurd hj (Nat.not_lt_zero _), hp⟩
  | M + 1, hex => by
    by_cases h0 : p 0 = true
    · exact ⟨0, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), h0⟩
    · have hp0 : p 0 = false := by cases h : p 0 <;> simp_all
      obtain ⟨r, hr, hpr⟩ := hex
      have hrpos : 0 < r := by
        cases r with
        | zero => simp [hp0] at hpr
        | succ _ => exact Nat.succ_pos _
      have hex' : ∃ r', r' ≤ M ∧ p (r' + 1) = true := ⟨r - 1, by omega, by rwa [show r - 1 + 1 = r by omega]⟩
      obtain ⟨r', hr', hlow, htrue⟩ := exists_first_true_le (fun j => p (j + 1)) M hex'
      refine ⟨r' + 1, by omega, ?_, htrue⟩
      intro j hj
      cases j with
      | zero => exact hp0
      | succ j' => exact hlow j' (by omega)

private theorem iterPairStep_periodic_shift (q pre per : Nat) (st₀ : Nat × Nat)
    (hper : 0 < per)
    (hcyc : iterPairStep q (pre + per) st₀ = iterPairStep q pre st₀) :
    ∀ W : Nat, ∃ k, k < pre + per ∧
      ∀ r, iterPairStep q (W + r) st₀ = iterPairStep q (k + r) st₀ := by
  have hmul : ∀ m, iterPairStep q (pre + m * per) st₀ = iterPairStep q pre st₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, show pre + (m * per + per) = (pre + per) + m * per by omega,
        iterPairStep_add, hcyc, ← iterPairStep_add, ih]
  intro W
  by_cases hW : W < pre + per
  · exact ⟨W, hW, fun _ => rfl⟩
  · let qdiv := (W - pre) / per
    let rem := (W - pre) % per
    have hrem : rem < per := Nat.mod_lt _ hper
    refine ⟨pre + rem, by omega, ?_⟩
    intro r
    have hdecomp : W = pre + qdiv * per + rem := by
      have hdm : per * qdiv + rem = W - pre := Nat.div_add_mod (W - pre) per
      have hmul' : per * qdiv = qdiv * per := Nat.mul_comm per qdiv
      omega
    rw [show W + r = (pre + qdiv * per) + (rem + r) by omega,
      iterPairStep_add, hmul qdiv, ← iterPairStep_add,
      show pre + (rem + r) = pre + rem + r by omega]

/-- Soundness of `checkPairOrbitMaskCeiling`: every masked phase has spatial cycle closure at
`(pre, pre + per)` and contains a `true` bit within `maxZ` steps from every depth `W : Nat`. -/
theorem checkPairOrbitMaskCeiling_sound
    (q phaseMask drvMask tgtMask pre per maxZ : Nat)
    (hchk : checkPairOrbitMaskCeiling q phaseMask drvMask tgtMask pre per maxZ = true) :
    0 < q ∧ 0 < per ∧ drvMask < 2 ^ q ∧ tgtMask < 2 ^ q ∧
    iterPairStep q (pre + per) (drvMask, tgtMask) = iterPairStep q pre (drvMask, tgtMask) ∧
    (∀ φ, phaseMask.testBit φ = true → ∀ W : Nat,
      ∃ r, r ≤ maxZ ∧
        (∀ j, j < r → ((iterPairStep q (W + j) (drvMask, tgtMask)).2).testBit φ = false) ∧
        ((iterPairStep q (W + r) (drvMask, tgtMask)).2).testBit φ = true) := by
  unfold checkPairOrbitMaskCeiling at hchk
  dsimp only at hchk
  split at hchk
  · cases hchk
  · rename_i hguard
    have hcond : 0 < q ∧ 0 < per ∧ maxZ ≤ 31 ∧ drvMask < 2 ^ q ∧ tgtMask < 2 ^ q := by
      have hg : (0 < q && 0 < per && maxZ ≤ 31 && drvMask < 2 ^ q && tgtMask < 2 ^ q) = true := by
        cases h : (0 < q && 0 < per && maxZ ≤ 31 && drvMask < 2 ^ q && tgtMask < 2 ^ q)
        · simp [h] at hguard
        · rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      exact ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2⟩
    obtain ⟨hq, hper, hmaxZ, hdrv, htgt⟩ := hcond
    let init := 31 - maxZ
    have hinit : init < 32 := by omega
    let i0 := if init.testBit 0 then phaseMask else 0
    let i1 := if init.testBit 1 then phaseMask else 0
    let i2 := if init.testBit 2 then phaseMask else 0
    let i3 := if init.testBit 3 then phaseMask else 0
    let i4 := if init.testBit 4 then phaseMask else 0
    let s0 : OrbitScanState := ⟨drvMask, tgtMask, i0, i1, i2, i3, i4⟩
    change (match scanLoop q phaseMask i0 i1 i2 i3 i4 pre s0 with
      | none => false
      | some s1 =>
        match scanLoop q phaseMask i0 i1 i2 i3 i4 per s1 with
        | none => false
        | some s2 =>
          if (s1.a != s2.a || s1.b != s2.b) = true then false
          else (scanLoop q phaseMask i0 i1 i2 i3 i4 maxZ s2).isSome) = true at hchk
    cases hs1 : scanLoop q phaseMask i0 i1 i2 i3 i4 pre s0 with
    | none => rw [hs1] at hchk; cases hchk
    | some s1 =>
      rw [hs1] at hchk
      dsimp only at hchk
      cases hs2 : scanLoop q phaseMask i0 i1 i2 i3 i4 per s1 with
      | none => rw [hs2] at hchk; cases hchk
      | some s2 =>
        rw [hs2] at hchk
        dsimp only at hchk
        split at hchk
        · cases hchk
        · rename_i hneq
          cases hs3 : scanLoop q phaseMask i0 i1 i2 i3 i4 maxZ s2 with
          | none => rw [hs3] at hchk; cases hchk
          | some s3 =>
            have ha : s1.a = s2.a := by
              by_cases h : s1.a = s2.a
              · exact h
              · exact False.elim (hneq (by simp [bne_iff_ne.mpr h]))
            have hb : s1.b = s2.b := by
              by_cases h : s1.b = s2.b
              · exact h
              · exact False.elim (hneq (by simp [bne_iff_ne.mpr h]))
            have hp1 := scanLoop_pair q phaseMask i0 i1 i2 i3 i4 pre s0 s1 hs1
            have hp2 := scanLoop_pair q phaseMask i0 i1 i2 i3 i4 per s1 s2 hs2
            have hcyc : iterPairStep q (pre + per) (drvMask, tgtMask) =
                iterPairStep q pre (drvMask, tgtMask) := by
              rw [iterPairStep_add, ← hp1, ← hp2, ha, hb]
            have hfull : scanLoop q phaseMask i0 i1 i2 i3 i4 (pre + per + maxZ) s0 = some s3 :=
              scanLoop_add q phaseMask i0 i1 i2 i3 i4 (pre + per) maxZ s0 s2 s3
                (scanLoop_add q phaseMask i0 i1 i2 i3 i4 pre per s0 s1 s2 hs1 hs2) hs3
            refine ⟨hq, hper, hdrv, htgt, hcyc, ?_⟩
            intro φ hφm W
            obtain ⟨k, hk, hshift⟩ :=
              iterPairStep_periodic_shift q pre per (drvMask, tgtMask) hper hcyc W
            have hex_k : ∃ r, r ≤ maxZ ∧
                ((iterPairStep q (k + r) (drvMask, tgtMask)).2).testBit φ = true := by
              by_cases hall : ∃ r, r ≤ maxZ ∧
                  ((iterPairStep q (k + r) (drvMask, tgtMask)).2).testBit φ = true
              · exact hall
              · exfalso
                have hall_false : ∀ r, r ≤ maxZ →
                    ((iterPairStep q (k + r) (drvMask, tgtMask)).2).testBit φ = false := by
                  intro r hr
                  cases hbit : ((iterPairStep q (k + r) (drvMask, tgtMask)).2).testBit φ with
                  | false => rfl
                  | true => exact False.elim (hall ⟨r, hr, hbit⟩)
                have hlen : pre + per + maxZ = k + (maxZ + 1 + (pre + per - 1 - k)) := by omega
                rw [hlen] at hfull
                obtain ⟨sk, hsk, hrest⟩ :=
                  scanLoop_split q phaseMask i0 i1 i2 i3 i4 k (maxZ + 1 + (pre + per - 1 - k)) s0 s3 hfull
                obtain ⟨sk', hsk', _⟩ :=
                  scanLoop_split q phaseMask i0 i1 i2 i3 i4 (maxZ + 1) (pre + per - 1 - k) sk s3 hrest
                have hv0 : val5 s0 φ = init := by
                  unfold val5
                  have hi : ∀ j, (if init.testBit j then phaseMask else 0).testBit φ = init.testBit j := by
                    intro j; cases init.testBit j <;> simp [hφm]
                  dsimp only [s0, i0, i1, i2, i3, i4]
                  rw [hi 0, hi 1, hi 2, hi 3, hi 4]
                  exact val5Bits_eq_of_lt_32 hinit
                have hge : init ≤ val5 sk φ :=
                  scanLoop_val5_ge q phaseMask init φ hinit hφm k s0 sk
                    (by rw [hv0]; exact Nat.le_refl _) hsk
                have hpk := scanLoop_pair q phaseMask i0 i1 i2 i3 i4 k s0 sk hsk
                have hzero_sk : ∀ r, r ≤ maxZ → ((iterPairStep q r (sk.a, sk.b)).2).testBit φ = false := by
                  intro r hr
                  rw [hpk, ← iterPairStep_add]
                  exact hall_false r hr
                have hlt31 := scanLoop_zeroRun_bound q phaseMask init φ hinit hφm maxZ sk sk' hsk' hzero_sk
                omega
            have hex_W : ∃ r, r ≤ maxZ ∧
                ((iterPairStep q (W + r) (drvMask, tgtMask)).2).testBit φ = true := by
              obtain ⟨r, hr, htrue⟩ := hex_k
              exact ⟨r, hr, by rw [hshift r]; exact htrue⟩
            exact exists_first_true_le
              (fun r => ((iterPairStep q (W + r) (drvMask, tgtMask)).2).testBit φ) maxZ hex_W

private theorem L_false_eq_F (X : Nat) :
    Rule30PeriodTwoLadder.L false X = IntegerForm.F X := by
  simp [Rule30PeriodTwoLadder.L, IntegerForm.F]

private theorem orb_false_eq_iter_F (t X : Nat) :
    orb (fun _ => false) X t = IntegerForm.iter IntegerForm.F t X := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orb_succ, ih]
    exact L_false_eq_F _

private theorem zrow_rowOfNat_eq_tr (X t : Nat) :
    Rule30ZeroBoundary.zrow (IntegerForm.rowOfNat X) t 1 = tr (fun _ => false) X t := by
  rw [IntegerForm.zrow_rowOfNat_col1, tr, orb_false_eq_iter_F]

/-- All-horizon (`∀ W`) first-disagreement theorem from a bit-parallel mask ceiling
certificate. -/
theorem all_horizon_first_disagreement_of_pairOrbitMask_ceiling
    (q phaseMask pre per maxZ : Nat) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hchk : checkPairOrbitMaskCeiling q phaseMask (enc c q) (enc τ q) pre per maxZ = true)
    (φ : Nat) (hφ : φ < q) (hφm : phaseMask.testBit φ = true) (W : Nat) :
    let cφ := fun t => c (t + φ)
    let τφ := fun t => τ (t + φ)
    let sW := seedOfSeq cφ W τφ
    ∃ r, r ≤ maxZ ∧
      (∀ t, t < W + r → tr cφ sW t = τφ t) ∧
      tr cφ sW (W + r) = !(τφ (W + r)) ∧
      (∀ t, t < W + r → Rule30DrivenLeft.L cφ (startOf sW) t (-1) = τφ t) ∧
      Rule30DrivenLeft.L cφ (startOf sW) (W + r) (-1) = !(τφ (W + r)) := by
  obtain ⟨hq, _, _, _, _, hrun⟩ :=
    checkPairOrbitMaskCeiling_sound q phaseMask (enc c q) (enc τ q) pre per maxZ hchk
  obtain ⟨r, hr, hzero, hone⟩ := hrun φ hφm W
  intro cφ τφ sW
  have hzero_seed : ∀ j, j < r → (seedOfSeq cφ (W + (maxZ + 1)) τφ).testBit (W + j) = false := by
    intro j hj
    rw [← iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc hτ (W + j) φ (W + (maxZ + 1)) hφ (by omega)]
    exact hzero j hj
  have hone_seed : (seedOfSeq cφ (W + (maxZ + 1)) τφ).testBit (W + r) = true := by
    rw [← iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc hτ (W + r) φ (W + (maxZ + 1)) hφ (by omega)]
    exact hone
  obtain ⟨hmatch, hflip⟩ :=
    seedOfSeq_first_disagreement cφ W (maxZ + 1) r τφ (by omega) hzero_seed hone_seed
  refine ⟨r, hr, hmatch, hflip, ?_, ?_⟩
  · intro t ht
    rw [← tr_eq_L_col_m1]
    exact hmatch t ht
  · rw [← tr_eq_L_col_m1]
    exact hflip

/-- All-horizon (`∀ W`) first-disagreement theorem from a single-phase ceiling
certificate. -/
theorem all_horizon_first_disagreement_of_pairOrbit_ceiling
    (q pre per φ maxZ : Nat) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hchk : checkPairOrbitPhaseCeiling q (enc c q) (enc τ q) pre per φ maxZ = true)
    (W : Nat) :
    let cφ := fun t => c (t + φ)
    let τφ := fun t => τ (t + φ)
    let sW := seedOfSeq cφ W τφ
    ∃ r, r ≤ maxZ ∧
      (∀ t, t < W + r → tr cφ sW t = τφ t) ∧
      tr cφ sW (W + r) = !(τφ (W + r)) ∧
      (∀ t, t < W + r → Rule30DrivenLeft.L cφ (startOf sW) t (-1) = τφ t) ∧
      Rule30DrivenLeft.L cφ (startOf sW) (W + r) (-1) = !(τφ (W + r)) := by
  unfold checkPairOrbitPhaseCeiling at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact all_horizon_first_disagreement_of_pairOrbitMask_ceiling q (2 ^ φ) pre per maxZ c τ hc hτ
    hchk.2 φ hchk.1 Nat.testBit_two_pow_self W

/-- No natural-number seed `X < 2 ^ W` matches `τ (t + φ)` across ticks `0 .. W + maxZ`. -/
theorem no_nat_lt_two_pow_match_of_pairOrbitMask_ceiling
    (q phaseMask pre per maxZ : Nat) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hchk : checkPairOrbitMaskCeiling q phaseMask (enc c q) (enc τ q) pre per maxZ = true)
    (φ : Nat) (hφ : φ < q) (hφm : phaseMask.testBit φ = true)
    (W X : Nat) (hX : X < 2 ^ W) :
    ¬ ∀ t, t ≤ W + maxZ → tr (fun t => c (t + φ)) X t = τ (t + φ) := by
  intro hall
  have hXeq : X = seedOfSeq (fun t => c (t + φ)) W (fun t => τ (t + φ)) := by
    have hmod := seedOfSeq_eq_mod (fun t => c (t + φ)) W X (fun t => τ (t + φ))
      (fun t ht => hall t (by omega))
    rw [Nat.mod_eq_of_lt hX] at hmod
    exact hmod.symm
  obtain ⟨r, hr, _, hflip, _, _⟩ :=
    all_horizon_first_disagreement_of_pairOrbitMask_ceiling q phaseMask pre per maxZ c τ hc hτ
      hchk φ hφ hφm W
  rw [← hXeq] at hflip
  have hmatch := hall (W + r) (by omega)
  rw [hmatch] at hflip
  cases h : τ (W + r + φ) <;> simp_all

/-- No left-half configuration `s : Int → Bool` supported on `{-W, ..., -1}` matches `τ (t + φ)`
across ticks `0 .. W + maxZ`. -/
theorem no_finSupp_left_match_of_pairOrbitMask_ceiling
    (q phaseMask pre per maxZ : Nat) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hchk : checkPairOrbitMaskCeiling q phaseMask (enc c q) (enc τ q) pre per maxZ = true)
    (φ : Nat) (hφ : φ < q) (hφm : phaseMask.testBit φ = true)
    (W : Nat) (s : Int → Bool) (hs : ∀ p : Int, p < -(W : Int) → s p = false) :
    ¬ ∀ t, t ≤ W + maxZ → Rule30DrivenLeft.L (fun t => c (t + φ)) s t (-1) = τ (t + φ) := by
  intro hall
  let X := enc (fun i => s (-1 - (i : Int))) W
  refine no_nat_lt_two_pow_match_of_pairOrbitMask_ceiling q phaseMask pre per maxZ c τ hc hτ
    hchk φ hφ hφm W X (enc_lt _ W) ?_
  intro t ht
  rw [tr_eq_L_col_m1]
  have hL : Rule30DrivenLeft.L (fun t => c (t + φ)) (startOf X) t (-1) =
      Rule30DrivenLeft.L (fun t => c (t + φ)) s t (-1) :=
    Rule30DrivenLeft.light_cone (k := t) (fun p _ hp => startOf_enc_eq hs p hp) t (Nat.le_refl t)
      (-1) (by omega) (by omega)
  rw [hL]
  exact hall t ht

/-- Zero-boundary corollary: for `c = fun _ => false`, no ZBL row `L : Nat → Bool` vanishing past
column `W` matches `τ (t + φ)` at column `1` across ticks `0 .. W + maxZ`. -/
theorem no_zrow_match_of_pairOrbitMask_ceiling
    (q phaseMask pre per maxZ : Nat) (τ : Nat → Bool)
    (hτ : ∀ t, τ (t + q) = τ t)
    (hchk : checkPairOrbitMaskCeiling q phaseMask (enc (fun _ => false) q) (enc τ q)
      pre per maxZ = true)
    (φ : Nat) (hφ : φ < q) (hφm : phaseMask.testBit φ = true)
    (W : Nat) (L : Nat → Bool) (hL : ∀ k, W < k → L k = false) :
    ¬ ∀ t, t ≤ W + maxZ → Rule30ZeroBoundary.zrow L t 1 = τ (t + φ) := by
  intro hall
  let s : Int → Bool := fun p => if p < 0 then L (-p).toNat else false
  have hs : ∀ p : Int, p < -(W : Int) → s p = false := by
    intro p hp
    dsimp only [s]
    rw [ite_eq_left (by omega)]
    exact hL (-p).toNat (by omega)
  refine no_finSupp_left_match_of_pairOrbitMask_ceiling q phaseMask pre per maxZ
    (fun _ => false) τ (fun _ => rfl) hτ hchk φ hφ hφm W s hs ?_
  intro t ht
  have hz := L_eq_zrow s t 1 (Nat.le_refl 1)
  rw [show -((1 : Nat) : Int) = -1 by rfl] at hz
  rw [hz]
  have hcongr : Rule30ZeroBoundary.zrow (fun j => s (-(j : Int))) t 1 =
      Rule30ZeroBoundary.zrow L t 1 := by
    apply zrow_congr
    intro j hj
    dsimp only [s]
    rw [ite_eq_left (by omega), show (- -(j : Int)).toNat = j by omega]
  rw [hcongr]
  exact hall t ht

/-- Integer-form zero-boundary corollary via `Rule30ZeroBoundary.IntegerForm.rowOfNat`. -/
theorem no_zrow_rowOfNat_match_of_pairOrbitMask_ceiling
    (q phaseMask pre per maxZ : Nat) (τ : Nat → Bool)
    (hτ : ∀ t, τ (t + q) = τ t)
    (hchk : checkPairOrbitMaskCeiling q phaseMask (enc (fun _ => false) q) (enc τ q)
      pre per maxZ = true)
    (φ : Nat) (hφ : φ < q) (hφm : phaseMask.testBit φ = true)
    (W X : Nat) (hX : X < 2 ^ W) :
    ¬ ∀ t, t ≤ W + maxZ →
      Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.IntegerForm.rowOfNat X) t 1 = τ (t + φ) := by
  intro hall
  refine no_nat_lt_two_pow_match_of_pairOrbitMask_ceiling q phaseMask pre per maxZ
    (fun _ => false) τ (fun _ => rfl) hτ hchk φ hφ hφm W X hX ?_
  intro t ht
  rw [← zrow_rowOfNat_eq_tr]
  exact hall t ht

/-! ### Section 4: Universal `W + 4 ^ q` disagreement deadline and `targetW011Gap8` example -/

/-- If bit `φ` of `(iterPairStep q k st₀).2` is `false` throughout the window
`W ≤ k < W + 4 ^ q`, then it is `false` for all `k ≥ W`. -/
theorem iterPairStep_white_all_of_window_four_pow
    (q : Nat) (hq : 0 < q) (st₀ : Nat × Nat)
    (h1 : st₀.1 < 2 ^ q) (h2 : st₀.2 < 2 ^ q)
    (φ W : Nat)
    (hwin : ∀ k, W ≤ k → k < W + 4 ^ q → ((iterPairStep q k st₀).2).testBit φ = false) :
    ∀ k, W ≤ k → ((iterPairStep q k st₀).2).testBit φ = false := by
  obtain ⟨pre, per, hper_pos, hbound, hstep_per⟩ :=
    iterPairStep_eventuallyPeriodic q hq st₀ h1 h2
  have hmul : ∀ m d, pre ≤ m → iterPairStep q (m + d * per) st₀ = iterPairStep q m st₀ := by
    intro m d hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul, show m + (d * per + per) = (m + d * per) + per by omega,
        hstep_per (m + d * per) (by omega), ih]
  intro k hk
  by_cases hpre : pre ≤ W
  · let qdiv := (k - W) / per
    let rem := (k - W) % per
    have hrem : rem < per := Nat.mod_lt _ hper_pos
    have hdecomp : k = (W + rem) + qdiv * per := by
      have hdm : per * qdiv + rem = k - W := Nat.div_add_mod (k - W) per
      have hcomm : per * qdiv = qdiv * per := Nat.mul_comm per qdiv
      omega
    rw [hdecomp, hmul (W + rem) qdiv (by omega)]
    exact hwin (W + rem) (by omega) (by omega)
  · by_cases hkpre : k < pre
    · exact hwin k hk (by omega)
    · let qdiv := (k - pre) / per
      let rem := (k - pre) % per
      have hrem : rem < per := Nat.mod_lt _ hper_pos
      have hdecomp : k = (pre + rem) + qdiv * per := by
        have hdm : per * qdiv + rem = k - pre := Nat.div_add_mod (k - pre) per
        have hcomm : per * qdiv = qdiv * per := Nat.mul_comm per qdiv
        omega
      rw [hdecomp, hmul (pre + rem) qdiv (by omega)]
      exact hwin (pre + rem) (by omega) (by omega)

/-- Universal disagreement deadline for every `q`-periodic driver `c` and `q`-periodic target `τ`
not both identically white: for every phase `φ`, every support bound `W`, and every left-half
configuration `s` vanishing below `-W`, column `-1` disagrees with `τ (t + φ)` before tick
`W + 4 ^ q`. -/
theorem periodic_target_disagreement_lt_add_four_pow
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W : Nat) (s : Int → Bool) (hs : ∀ p : Int, p < -(W : Int) → s p = false) :
    ∃ t, t < W + 4 ^ q ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) := by
  by_cases hex : ∃ t, t < W + 4 ^ q ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ)
  · exact hex
  · exfalso
    have hall : ∀ t, t < W + 4 ^ q → Rule30DrivenLeft.L c s t (-1) = τ (t + φ) := by
      intro t ht
      by_cases heq : Rule30DrivenLeft.L c s t (-1) = τ (t + φ)
      · exact heq
      · exact False.elim (hex ⟨t, ht, heq⟩)
    let φ₀ := φ % q
    let τφ : Nat → Bool := fun t => τ (t + φ₀)
    have hτφ_per : ∀ t, τφ (t + q) = τφ t := by
      intro t
      dsimp only [τφ]
      rw [show t + q + φ₀ = (t + φ₀) + q by omega, hτ]
    have hτ_shift : ∀ t, τ (t + φ) = τφ t := by
      intro t
      dsimp only [τφ, φ₀]
      rw [periodic_mod hq hτ (t + φ), periodic_mod hq hτ (t + φ % q)]
      congr 1
      rw [Nat.add_mod t φ q, Nat.add_mod t (φ % q) q, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
    let X := enc (fun i => s (-1 - (i : Int))) W
    have hX : X < 2 ^ W := enc_lt _ W
    have hL_eq_tr : ∀ t, Rule30DrivenLeft.L c s t (-1) = tr c X t := by
      intro t
      rw [tr_eq_L_col_m1]
      exact Rule30DrivenLeft.light_cone (k := t) (fun p _ hp => (startOf_enc_eq hs p hp).symm)
        t (Nat.le_refl t) (-1) (by omega) (by omega)
    have hX_match : ∀ t, t < W + 4 ^ q → tr c X t = τφ t := by
      intro t ht
      rw [← hL_eq_tr, ← hτ_shift]
      exact hall t ht
    have hX_lt_win : X < 2 ^ (W + 4 ^ q) :=
      Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (Nat.le_add_right W (4 ^ q)))
    have hseed_win : seedOfSeq c (W + 4 ^ q) τφ = X := by
      have hmod := seedOfSeq_eq_mod c (W + 4 ^ q) X τφ hX_match
      rw [Nat.mod_eq_of_lt hX_lt_win] at hmod
      exact hmod
    have hwin_white : ∀ k, W ≤ k → k < W + 4 ^ q →
        ((iterPairStep q k (enc c q, enc τφ q)).2).testBit 0 = false := by
      intro k hk hlt
      have hconj := iterPairStep_snd_testBit_eq_seedOfSeq q hq c τφ hc hτφ_per
        k 0 (W + 4 ^ q) hq hlt
      simp only [Nat.add_zero] at hconj
      rw [hconj, hseed_win]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) hk))
    have hall_white : ∀ k, W ≤ k →
        ((iterPairStep q k (enc c q, enc τφ q)).2).testBit 0 = false :=
      iterPairStep_white_all_of_window_four_pow q hq (enc c q, enc τφ q)
        (enc_lt c q) (enc_lt τφ q) 0 W hwin_white
    have hseed_eq : ∀ N, W ≤ N → seedOfSeq c N τφ = X := by
      intro N hN
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hkW : k < W
      · have hpreN := seedOfSeq_prefix_consistent c W (N - W) τφ
        rw [show W + (N - W) = N by omega] at hpreN
        have hpreW := seedOfSeq_prefix_consistent c W (4 ^ q) τφ
        have hbN : (seedOfSeq c N τφ).testBit k = (seedOfSeq c W τφ).testBit k := by
          rw [← hpreN, Nat.testBit_mod_two_pow]
          simp [hkW]
        have hbW : (seedOfSeq c (W + 4 ^ q) τφ).testBit k = (seedOfSeq c W τφ).testBit k := by
          rw [← hpreW, Nat.testBit_mod_two_pow]
          simp [hkW]
        rw [hbN, ← hbW, hseed_win]
      · by_cases hkN : k < N
        · have hconj := iterPairStep_snd_testBit_eq_seedOfSeq q hq c τφ hc hτφ_per
            k 0 N hq hkN
          simp only [Nat.add_zero] at hconj
          rw [← hconj, hall_white k (by omega)]
          exact (Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))).symm
        · have hNlt := seedOfSeq_lt c N τφ
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hNlt (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))]
    have hall_t : ∀ t, Rule30DrivenLeft.L c s t (-1) = τ (t + φ) := by
      intro t
      let N := max W (t + 1)
      rw [hL_eq_tr, ← hseed_eq N (Nat.le_max_left _ _),
        tr_seedOfSeq c N τφ t (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_max_right _ _)),
        hτ_shift]
    by_cases hnonempty : (∃ p : Int, p < 0 ∧ s p = true) ∨ (∃ t, c t = true)
    · have hc_ep : Rule30Jen.EventuallyPeriodic c := ⟨0, q, hq, fun t _ => hc t⟩
      have hcol_ep : Rule30Jen.EventuallyPeriodic (fun t => Rule30DrivenLeft.L c s t (-1)) :=
        ⟨0, q, hq, fun t _ => by
          dsimp only
          rw [hall_t, hall_t, show t + q + φ = (t + φ) + q by omega, hτ]⟩
      exact Rule30DrivenLeft.no_periodic_column_of_bounded hs hnonempty hc_ep
        (by omega : (-1 : Int) < 0) hcol_ep
    · have hs_white : ∀ p : Int, p < 0 → s p = false := by
        intro p hp
        cases hsp : s p with
        | false => rfl
        | true => exact False.elim (hnonempty (Or.inl ⟨p, hp, hsp⟩))
      have hc_white : ∀ t, c t = false := by
        intro t
        cases hct : c t with
        | false => rfl
        | true => exact False.elim (hnonempty (Or.inr ⟨t, hct⟩))
      have hL_white : ∀ t (p : Int), p < 0 → Rule30DrivenLeft.L c s t p = false := by
        intro t
        induction t with
        | zero =>
          intro p hp
          rw [Rule30DrivenLeft.L_zero hp, hs_white p hp]
        | succ t ih =>
          intro p hp
          rw [Rule30DrivenLeft.L_succ hp, ih (p - 1) (by omega), ih p hp]
          by_cases hp1 : p + 1 < 0
          · rw [ih (p + 1) hp1]; rfl
          · have heq0 : p + 1 = 0 := by omega
            rw [heq0, Rule30DrivenLeft.L_col0, hc_white]; rfl
      have hτ_white : ∀ t, τ (t + φ) = false := by
        intro t
        rw [← hall_t t, hL_white t (-1) (by omega)]
      rcases hne with ⟨t0, ht0⟩ | ⟨t0, ht0⟩
      · rw [hc_white t0] at ht0; cases ht0
      · have hτ_mul : ∀ m, τ (t0 + m * q) = τ t0 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.succ_mul, show t0 + (m * q + q) = (t0 + m * q) + q by omega, hτ, ih]
        have hbad := hτ_white (t0 + φ * q - φ)
        have hle : φ ≤ φ * q := by
          calc φ = φ * 1 := (Nat.mul_one φ).symm
            _ ≤ φ * q := Nat.mul_le_mul_left φ hq
        rw [show t0 + φ * q - φ + φ = t0 + φ * q by omega, hτ_mul φ, ht0] at hbad
        cases hbad

/-- Natural-number seed corollary of `periodic_target_disagreement_lt_add_four_pow`:
for every `X < 2 ^ W`, `tr c X` disagrees with `τ (t + φ)` before tick `W + 4 ^ q`. -/
theorem periodic_target_nat_seed_disagreement_lt_add_four_pow
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W X : Nat) (hX : X < 2 ^ W) :
    ∃ t, t < W + 4 ^ q ∧ tr c X t ≠ τ (t + φ) := by
  have hs : ∀ p : Int, p < -(W : Int) → startOf X p = false := by
    intro p hp
    have hp0 : p < 0 := by omega
    simp only [startOf, ite_eq_left hp0]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨t, ht, hne_t⟩ :=
    periodic_target_disagreement_lt_add_four_pow q hq c τ hc hτ hne φ W (startOf X) hs
  exact ⟨t, ht, by rwa [tr_eq_L_col_m1]⟩

/-- Zero-boundary corollary of `periodic_target_disagreement_lt_add_four_pow`:
for every `q`-periodic target `τ` with at least one black tick and every `L₀ : Nat → Bool`
vanishing beyond column `W`, column `1` of `Rule30ZeroBoundary.zrow L₀` disagrees with `τ (t + φ)`
before tick `W + 4 ^ q`. -/
theorem periodic_target_zrow_disagreement_lt_add_four_pow
    (q : Nat) (hq : 0 < q) (τ : Nat → Bool)
    (hτ : ∀ t, τ (t + q) = τ t) (hne : ∃ t, τ t = true)
    (φ W : Nat) (L₀ : Nat → Bool) (hL₀ : ∀ i, W < i → L₀ i = false) :
    ∃ t, t < W + 4 ^ q ∧ Rule30ZeroBoundary.zrow L₀ t 1 ≠ τ (t + φ) := by
  let s : Int → Bool := fun p => if p < 0 then L₀ (-p).toNat else false
  have hs : ∀ p : Int, p < -(W : Int) → s p = false := by
    intro p hp
    dsimp only [s]
    rw [ite_eq_left (by omega)]
    exact hL₀ (-p).toNat (by omega)
  obtain ⟨t, ht, hne_t⟩ :=
    periodic_target_disagreement_lt_add_four_pow q hq (fun _ => false) τ (fun _ => rfl) hτ
      (Or.inr hne) φ W s hs
  have hz := L_eq_zrow s t 1 (Nat.le_refl 1)
  rw [show -((1 : Nat) : Int) = -1 by rfl] at hz
  have hcongr : Rule30ZeroBoundary.zrow (fun j => s (-(j : Int))) t 1 =
      Rule30ZeroBoundary.zrow L₀ t 1 := by
    apply zrow_congr
    intro j hj
    dsimp only [s]
    rw [ite_eq_left (by omega), show (- -(j : Int)).toNat = j by omega]
  exact ⟨t, ht, by rwa [hz, hcongr] at hne_t⟩

/-! #### Worked example: `targetW011Gap8` (`q = 24`, `pre = 1508`, `per = 14985`, `maxZ = 16`) -/

/-- Effective period-3 boundary driver for `011` (`t % 3 = 1` is black). -/
def drv011 (t : Nat) : Bool := t % 3 == 1

/-- Periodic column-`-1` target for `011` (`(*, 0, 1)` skeleton) with negated phase-0 bit word `gate`
(phase `0` of column `-1` is `!gate`, phase `1` is `false`, phase `2` is `true`). -/
def target011OfGate (gate : List Bool) (t : Nat) : Bool :=
  match t % 3 with
  | 0 => !(gate.getD ((t / 3) % gate.length) false)
  | 1 => false
  | _ => true

private theorem drv011_periodic (m : Nat) (t : Nat) : drv011 (t + 3 * m) = drv011 t := by
  unfold drv011
  rw [show (t + 3 * m) % 3 = t % 3 by omega]

private theorem target011OfGate_periodic (gate : List Bool) (t : Nat) :
    target011OfGate gate (t + 3 * gate.length) = target011OfGate gate t := by
  unfold target011OfGate
  have hmod : (t + 3 * gate.length) % 3 = t % 3 := by omega
  have hdiv : (t + 3 * gate.length) / 3 = t / 3 + gate.length := by omega
  rw [hmod, hdiv, Nat.add_mod_right]

/-- Period-3 `011` target with period-8 gate `[false, true, true, true, true, true, true, true]`
(`q = 24`). -/
def targetW011Gap8 : Nat → Bool :=
  target011OfGate [false, true, true, true, true, true, true, true]

private theorem check_w011_gap8_all :
    checkPairOrbitAllCeiling 24 (enc drv011 24) (enc targetW011Gap8 24) 1508 14985 16 = true := by
  decide +kernel

/-- All-horizon (`∀ W`) breakdown with ceiling `r ≤ 16` for `targetW011Gap8` at every phase `φ < 24`
(including all 8 aligned phases `φ ∈ {0, 3, 6, 9, 12, 15, 18, 21}`), sharpening `t < W + 4 ^ 24`
to `t ≤ W + 16` on this target via `checkPairOrbitAllCeiling`. -/
theorem w011_gap8_all_horizon_breakdown (φ : Nat) (hφ : φ < 24) (W : Nat) :
    let cφ := fun t => drv011 (t + φ)
    let τφ := fun t => targetW011Gap8 (t + φ)
    let sW := seedOfSeq cφ W τφ
    ∃ r, r ≤ 16 ∧
      (∀ t, t < W + r → tr cφ sW t = τφ t) ∧
      tr cφ sW (W + r) = !(τφ (W + r)) ∧
      (∀ t, t < W + r → Rule30DrivenLeft.L cφ (startOf sW) t (-1) = τφ t) ∧
      Rule30DrivenLeft.L cφ (startOf sW) (W + r) (-1) = !(τφ (W + r)) :=
  all_horizon_first_disagreement_of_pairOrbitMask_ceiling 24 (phaseMaskAligned 1 24) 1508 14985 16
    drv011 targetW011Gap8 (drv011_periodic 8)
    (target011OfGate_periodic [false, true, true, true, true, true, true, true])
    check_w011_gap8_all φ hφ (by rw [phaseMaskAligned_testBit]; simp [hφ, Nat.mod_one]) W

/-- Finite-support exclusion with ceiling `W + 16` for `targetW011Gap8` at every phase `φ < 24`. -/
theorem w011_gap8_no_finSupp_match (φ : Nat) (hφ : φ < 24)
    (W : Nat) (s : Int → Bool) (hs : ∀ p : Int, p < -(W : Int) → s p = false) :
    ¬ ∀ t, t ≤ W + 16 → Rule30DrivenLeft.L (fun t => drv011 (t + φ)) s t (-1) =
      targetW011Gap8 (t + φ) :=
  no_finSupp_left_match_of_pairOrbitMask_ceiling 24 (phaseMaskAligned 1 24) 1508 14985 16
    drv011 targetW011Gap8 (drv011_periodic 8)
    (target011OfGate_periodic [false, true, true, true, true, true, true, true])
    check_w011_gap8_all φ hφ (by rw [phaseMaskAligned_testBit]; simp [hφ, Nat.mod_one]) W s hs

end Rule30SidewaysPairCeilings
end Ruliology.CellularAutomata
