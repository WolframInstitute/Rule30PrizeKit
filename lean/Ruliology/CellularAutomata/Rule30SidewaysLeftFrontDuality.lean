module

public import Ruliology.CellularAutomata.Rule30SidewaysOpenChainPlateaus
public import Ruliology.CellularAutomata.Rule30LayeredSemigroupLadders

/-!
# Rule 30: left-front duality and exact open-chain plateaus through `q = 39`

Builds on `Rule30SidewaysOpenChainPlateaus` and `Rule30LayeredSemigroupLadders` to establish an
exact, horizon-independent equivalence between the sideways open-chain white-run ceiling
`OpenWhiteCeiling q (q + d + 1)` and the existence of a set bit at index `t ≤ d` in every Rule 30
driven left half-row `Rule30PeriodTwoLadder.orb c 0 j` (`1 ≤ j ≤ q`, starting from all-white `0`
under a center driver `c : Nat → Bool` with `c 0 = true`), together with constructive periodic
driver/target witness reconstruction and exact open-chain ceilings through `q = 39`.

Under left-front duality, the reachable set `F_j = {orb c 0 j | c 0 = true}` (`F_1 = {1}`) is
horizon-independent and grows slowly because odd half-rows do not branch under
`Rule30PeriodTwoLadder.L` (`Rule30PeriodTwoLadder.L_eq_L_false`): direct enumeration gives
`|F_22| = 57`, `|F_30| = 129`, `|F_36| = 232`, `|F_39| = 297`, and `∑_{j=1}^{39} |F_j| = 3,052`
(all layer cardinalities computed, not proved in this module). Direct computation beyond `q = 39`
gives surplus `11` on `39 ≤ q ≤ 47`, `12` at `q = 48` (`|F_48| = 815`), `13` at `q = 49`, `14` on
`50 ≤ q ≤ 67`, `15` at `q = 68`, and `16` on `69 ≤ q ≤ 75` (computed, not proved in this module).

1. Bit-width invariants for `Rule30PeriodTwoLadder.L` and `orb`:
   * `L_bounds`, `orb_bounds`, `orb_ne_zero`, and `orb_congr_driver`: `L b` maps
     `[2 ^ (j - 1), 2 ^ j)` into `[2 ^ j, 2 ^ (j + 1))`, so `orb c 0 j ∈ [2 ^ (j - 1), 2 ^ j)`
     whenever `1 ≤ j` and `c 0 = true`.
2. Exact horizon-independent left-front duality and constructive witness reconstruction:
   * `openWhiteCeiling_of_orb_bound`: factoring any nonzero `(u₀, v₀) < 2 ^ q` by its common
     trailing-zero shift `j₀ < q` and inducting on `r = 0 .. q - j₀` shows that
     `∀ 1 ≤ j ≤ q, ∀ c, c 0 = true → ∃ t, t ≤ d ∧ (orb c 0 j).testBit t = true` implies
     `OpenWhiteCeiling q (q + d + 1)`.
   * `witnessPairOfDriver`, `witnessPairOfDriver_bounds`, and `witnessPairOfDriver_exact_white_run`:
     for every `j ≥ 1`, `c : Nat → Bool` with `c 0 = true`, and `d` such that `(orb c 0 j)` has
     bit `d` set and all lower bits clear, setting `u' := enc c j` and
     `v' := enc (fun r => (orb c 0 r).testBit 0) j` realizes an open-chain white run of exact
     length `j + d` with first black bit `0` at step `j + d`.
   * `exists_periodic_driver_disagreement_of_driver`, `not_openWhiteCeiling_of_orb_surplus`, and
     `openWhiteCeiling_iff_orb_surplus`: exact equivalence `OpenWhiteCeiling q (q + d + 1) ↔`
     `∀ j, 1 ≤ j → j ≤ q → ∀ c, c 0 = true → ∃ t, t ≤ d ∧ (orb c 0 j).testBit t = true`.
3. Membership-preserving left-front evaluator and exact plateaus through `q = 39`:
   * A private membership-preserving layer evaluator (`frontLayer`, `maxFrontSurplusList`, reusing
     `Rule30LayeredSemigroupLadders.mergeAllAux` and `mem_mergeAllAux_iff`) verified by one
     `decide +kernel` check (`maxFrontSurplusList 39 = frontSurplus39`) certifies:
     - `exact_openWhiteCeiling_le_thirtynine`: exact `OpenWhiteCeiling q (q + S + 1) ∧`
       `¬ OpenWhiteCeiling q (q + S)` for every `1 ≤ q ≤ 39` indexed in `frontSurplus39`.
     - `lower_bound_le_thirtynine`: universal `¬ OpenWhiteCeiling q (q + S)` and constructive
       `q`-periodic first-disagreement witnesses at `t = q + S` for every `q ≥ q₀`.
     - `openWhiteCeiling_lift_le_thirtynine`: universal top-quotient lift
       `OpenWhiteCeiling q (2 * q - s + S + 1)` for every `q ≥ s` from any table entry `(s, S)`
       (containing `2 * q - 2` at `s = 5`, `2 * q - 8` at `s = 14`, and `2 * q - 27` at `s = 36`).
     - `periodic_target_disagreement_lt_add_sub_twentyseven`: concrete `q ≥ 36` bounded-support
       disagreement deadline `t < W + (2 * q - 27)` instantiated from `s = 36`.

No link to `fits3`, `GapOK`, or a right half; aperiodic gate streams are not addressed. Core Lean
only; only the single `q = 39` table check (`maxFrontSurplusList_thirty_nine`) uses
`decide +kernel`. `Q01`, `Q01Gap`, `Left001`, `Left011`, and the Rule 30 Prize problems remain
open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30SidewaysLeftFrontDuality

open Rule30PeriodTwoLadder (L rn orb orb_succ testBit_L L_eq_L_false enc enc_lt testBit_enc)
open Rule30LayeredSemigroupLadders (mergeAllAux mem_mergeAllAux_iff)
open Rule30SidewaysOpenChainPlateaus (iterOpenPairStep iterOpenPairStep_succ
  iterOpenPairStep_lt_two_pow openPairStep_shiftLeft_one_testBit_zero
  iterOpenPairStep_shiftLeft_one_of_white openSeq openSeq_step OpenWhiteCeiling
  openWhiteCeiling_lift openWhiteCeiling_of_add
  periodic_target_disagreement_lt_add_of_openWhiteCeiling
  exists_periodic_driver_disagreement_of_open_witness)

/-! ### Section 1: Bit-width invariants for `Rule30PeriodTwoLadder.L` and `orb` -/

private theorem testBit_top_of_bounds {j x : Nat} (hj : 1 ≤ j)
    (hlo : 2 ^ (j - 1) ≤ x) (hhi : x < 2 ^ j) :
    x.testBit (j - 1) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    calc 2 ^ j = 2 ^ ((j - 1) + 1) := by rw [show (j - 1) + 1 = j by omega]
      _ = 2 ^ (j - 1) * 2 := Nat.pow_succ 2 (j - 1)
      _ = 2 * 2 ^ (j - 1) := Nat.mul_comm _ _
  have hdiv : x / 2 ^ (j - 1) = 1 := by
    have hpos : 0 < 2 ^ (j - 1) := Nat.two_pow_pos (j - 1)
    have h1 : 1 ≤ x / 2 ^ (j - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have h2 : x / 2 ^ (j - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  rw [hdiv]
  decide

/-- Highest-bit invariant for `Rule30PeriodTwoLadder.L`: for every center bit `b` and `j ≥ 1`,
`L b` maps `[2 ^ (j - 1), 2 ^ j)` into `[2 ^ j, 2 ^ (j + 1))`. -/
theorem L_bounds (b : Bool) {j x : Nat} (hj : 1 ≤ j)
    (hlo : 2 ^ (j - 1) ≤ x) (hhi : x < 2 ^ j) :
    2 ^ j ≤ L b x ∧ L b x < 2 ^ (j + 1) := by
  constructor
  · apply Classical.byContradiction
    intro hlt
    have hf : (L b x).testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_not_le hlt)
    have ht : (L b x).testBit j = true := by
      rw [testBit_L]
      have h1 : x.testBit (j + 1) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 : x.testBit j = false := Nat.testBit_lt_two_pow hhi
      have h3 : rn b x j = true := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        simp only [rn]
        exact testBit_top_of_bounds hj hlo hhi
      rw [h1, h2, h3]
      rfl
    rw [hf] at ht
    cases ht
  · unfold L
    have hshr : x >>> 1 < 2 ^ (j + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ]; omega
    have hx' : x < 2 ^ (j + 1) := by
      rw [Nat.pow_succ]; omega
    have hshl : x <<< 1 < 2 ^ (j + 1) := by
      rw [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    have hb : b.toNat < 2 ^ (j + 1) := by
      have h4 : 2 ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      cases b <;> simp <;> omega
    exact Nat.xor_lt_two_pow hshr (Nat.or_lt_two_pow hx' (Nat.or_lt_two_pow hshl hb))

/-- Bit-width invariant for `Rule30PeriodTwoLadder.orb c 0 j`: whenever `1 ≤ j` and `c 0 = true`,
`orb c 0 j ∈ [2 ^ (j - 1), 2 ^ j)`. -/
theorem orb_bounds {j : Nat} (hj : 1 ≤ j) {c : Nat → Bool} (hc0 : c 0 = true) :
    2 ^ (j - 1) ≤ orb c 0 j ∧ orb c 0 j < 2 ^ j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  clear hj
  induction k with
  | zero =>
    have h1 : orb c 0 1 = 1 := by
      change L (c 0) 0 = 1
      rw [hc0]; rfl
    simp [h1]
  | succ k ih =>
    rw [orb_succ]
    simp only [Nat.add_sub_cancel] at ih ⊢
    exact L_bounds (c (k + 1)) (by omega) ih.1 ih.2

/-- Every driven left half-row `orb c 0 j` (`1 ≤ j`, `c 0 = true`) is nonzero. -/
theorem orb_ne_zero {j : Nat} (hj : 1 ≤ j) {c : Nat → Bool} (hc0 : c 0 = true) :
    orb c 0 j ≠ 0 := by
  have h := (orb_bounds hj hc0).1
  have hpos := Nat.two_pow_pos (j - 1)
  omega

/-- `orb c 0 j` depends only on the driver prefix `c 0, ..., c (j - 1)`. -/
theorem orb_congr_driver {j : Nat} {c₁ c₂ : Nat → Bool}
    (h : ∀ r, r < j → c₁ r = c₂ r) :
    orb c₁ 0 j = orb c₂ 0 j := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [orb_succ, orb_succ, h k (by omega), ih (fun r hr => h r (by omega))]

private def firstOneFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x =>
    match Nat.beq (x % 2) 1 with
    | true => 0
    | false => 1 + firstOneFuel fuel (x / 2)

private theorem testBit_firstOneFuel : ∀ {fuel x : Nat}, x ≠ 0 → x < 2 ^ fuel →
    x.testBit (firstOneFuel fuel x) = true
  | 0, x, hx, hlt => by simp at hlt; omega
  | fuel + 1, x, hx, hlt => by
    unfold firstOneFuel
    cases hodd : Nat.beq (x % 2) 1 with
    | true =>
      have h1 : x % 2 = 1 := Nat.eq_of_beq_eq_true hodd
      rw [Nat.testBit_zero]; simp [h1]
    | false =>
      have he : x % 2 = 0 := by have := Nat.ne_of_beq_eq_false hodd; omega
      have hdiv_ne : x / 2 ≠ 0 := by omega
      have hdiv_lt : x / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hlt; omega
      rw [show 1 + firstOneFuel fuel (x / 2) = firstOneFuel fuel (x / 2) + 1 by omega,
        Nat.testBit_succ]
      exact testBit_firstOneFuel hdiv_ne hdiv_lt

private theorem testBit_lt_firstOneFuel : ∀ {fuel x t : Nat}, x ≠ 0 → x < 2 ^ fuel →
    t < firstOneFuel fuel x → x.testBit t = false
  | 0, _, _, _, _, ht => by simp [firstOneFuel] at ht
  | fuel + 1, x, t, hx, hlt, ht => by
    unfold firstOneFuel at ht
    cases hodd : Nat.beq (x % 2) 1 with
    | true => simp [hodd] at ht
    | false =>
      simp only [hodd] at ht
      have he : x % 2 = 0 := by have := Nat.ne_of_beq_eq_false hodd; omega
      have hdiv_ne : x / 2 ≠ 0 := by omega
      have hdiv_lt : x / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hlt; omega
      cases t with
      | zero => rw [Nat.testBit_zero]; simp [he]
      | succ k =>
        rw [Nat.testBit_succ]
        exact testBit_lt_firstOneFuel hdiv_ne hdiv_lt (by omega)

private theorem firstOneFuel_lt : ∀ {fuel x : Nat}, x ≠ 0 → x < 2 ^ fuel →
    firstOneFuel fuel x < fuel
  | 0, x, hx, hlt => by simp at hlt; omega
  | fuel + 1, x, hx, hlt => by
    unfold firstOneFuel
    cases hodd : Nat.beq (x % 2) 1 with
    | true => dsimp only; omega
    | false =>
      dsimp only
      have he : x % 2 = 0 := by have := Nat.ne_of_beq_eq_false hodd; omega
      have hdiv_ne : x / 2 ≠ 0 := by omega
      have hdiv_lt : x / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hlt; omega
      have ih := firstOneFuel_lt hdiv_ne hdiv_lt
      omega

/-! ### Section 2: Horizon-independent left-front duality and constructive witnesses -/

private theorem iterOpenPairStep_unshift_one_white_run {L_run : Nat} {u v : Nat}
    (hwhite : ∀ r, r < L_run →
      ((iterOpenPairStep r (u <<< 1, v <<< 1)).2).testBit 0 = false) :
    ∀ t, t < L_run - 1 → ((iterOpenPairStep t (u, v)).2).testBit 0 = false := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    have hprev : ∀ r, r < t → ((iterOpenPairStep r (u, v)).2).testBit 0 = false :=
      fun r hr => ih r hr (by omega)
    have hstep := iterOpenPairStep_shiftLeft_one_of_white t (u, v) hprev t (Nat.le_refl t)
    have hnext := hwhite (t + 1) (by omega)
    rw [iterOpenPairStep_succ, hstep, openPairStep_shiftLeft_one_testBit_zero] at hnext
    exact hnext

private theorem iterOpenPairStep_unshift_white_run :
    ∀ (k L_run u v : Nat),
      (∀ r, r < L_run → ((iterOpenPairStep r (u <<< k, v <<< k)).2).testBit 0 = false) →
      ∀ t, t < L_run - k → ((iterOpenPairStep t (u, v)).2).testBit 0 = false
  | 0, _, _, _, hwhite, t, ht => hwhite t (by omega)
  | k + 1, L_run, u, v, hwhite, t, ht => by
    have hshift : ∀ r,
        ((iterOpenPairStep r ((u <<< k) <<< 1, (v <<< k) <<< 1)).2).testBit 0 =
        ((iterOpenPairStep r (u <<< (k + 1), v <<< (k + 1))).2).testBit 0 := by
      intro r
      have hu : (u <<< k) <<< 1 = u <<< (k + 1) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc]
      have hv : (v <<< k) <<< 1 = v <<< (k + 1) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc]
      rw [hu, hv]
    have h1 := iterOpenPairStep_unshift_one_white_run (L_run := L_run)
      (u := u <<< k) (v := v <<< k) (fun r hr => by rw [hshift r]; exact hwhite r hr)
    exact iterOpenPairStep_unshift_white_run k (L_run - 1) u v h1 t (by omega)

private theorem openSeq_testBit_succ_col (u v t r : Nat) :
    ((iterOpenPairStep t (u, v)).2).testBit (r + 1) =
      xor (((iterOpenPairStep (t + 1) (u, v)).2).testBit r)
        (((iterOpenPairStep t (u, v)).2).testBit r ||
          (if t = 0 then u.testBit r else ((iterOpenPairStep (t - 1) (u, v)).2).testBit r)) := by
  have hstep := openSeq_step u v t
  have hbit := congrArg (·.testBit r) hstep
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    show 1 + r = r + 1 by omega] at hbit
  have hprev : (openSeq u v t).testBit r =
      (if t = 0 then u.testBit r else ((iterOpenPairStep (t - 1) (u, v)).2).testBit r) := by
    cases t <;> rfl
  change ((iterOpenPairStep (t + 1) (u, v)).2).testBit r =
    xor (((iterOpenPairStep t (u, v)).2).testBit (r + 1))
      (((iterOpenPairStep t (u, v)).2).testBit r || (openSeq u v t).testBit r) at hbit
  rw [hprev] at hbit
  rw [hbit]
  cases (((iterOpenPairStep t (u, v)).2).testBit (r + 1)) <;>
    cases (((iterOpenPairStep t (u, v)).2).testBit r ||
      (if t = 0 then u.testBit r else ((iterOpenPairStep (t - 1) (u, v)).2).testBit r)) <;> rfl

private theorem orb_testBit_succ_step (c : Nat → Bool) (r t : Nat) :
    (orb c 0 (r + 1)).testBit t =
      xor ((orb c 0 r).testBit (t + 1))
        ((orb c 0 r).testBit t ||
          (if t = 0 then c r else (orb c 0 r).testBit (t - 1))) := by
  rw [orb_succ, testBit_L]
  cases t with
  | zero => rfl
  | succ m => rfl

private theorem orb_testBit_eq_iterOpenPairStep {u v K : Nat}
    (hwhite : ∀ t, t < K → ((iterOpenPairStep t (u, v)).2).testBit 0 = false) :
    ∀ r t, t < K - r →
      (orb u.testBit 0 r).testBit t = ((iterOpenPairStep t (u, v)).2).testBit r := by
  intro r
  induction r with
  | zero =>
    intro t ht
    rw [hwhite t (by omega)]
    simp [orb]
  | succ r ih =>
    intro t ht
    rw [orb_testBit_succ_step, openSeq_testBit_succ_col,
      ih (t + 1) (by omega), ih t (by omega)]
    cases t with
    | zero => rfl
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih m (by omega)]

private theorem shiftRight_shiftLeft_eq_of_low_zero {x k : Nat}
    (hlow : ∀ t, t < k → x.testBit t = false) :
    (x >>> k) <<< k = x := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_shiftLeft]
  by_cases ht : k ≤ t
  · simp only [ht, decide_true, Bool.true_and, Nat.testBit_shiftRight,
      show k + (t - k) = t by omega]
  · simp only [ht, decide_false, Bool.false_and]
    exact (hlow t (by omega)).symm

private theorem shiftRight_lt_two_pow_sub {x q k : Nat} (hx : x < 2 ^ q) (hk : k ≤ q) :
    x >>> k < 2 ^ (q - k) := by
  rw [Nat.shiftRight_eq_div_pow]
  have hmul : 2 ^ q = 2 ^ k * 2 ^ (q - k) := by
    rw [← Nat.pow_add, show k + (q - k) = q by omega]
  rw [hmul] at hx
  exact Nat.div_lt_of_lt_mul hx

/-- Soundness direction of left-front duality: if every driven left half-row `orb c 0 j`
(`1 ≤ j ≤ q`, `c 0 = true`) has a set bit at some index `t ≤ d`, then
`OpenWhiteCeiling q (q + d + 1)` holds. -/
theorem openWhiteCeiling_of_orb_bound {q d : Nat}
    (hbound : ∀ j, 1 ≤ j → j ≤ q → ∀ c : Nat → Bool, c 0 = true →
      ∃ t, t ≤ d ∧ (orb c 0 j).testBit t = true) :
    OpenWhiteCeiling q (q + d + 1) := by
  intro u₀ v₀ hu₀ hv₀ hwhite
  apply Classical.byContradiction
  intro hne
  have hne_or : u₀ ≠ 0 ∨ v₀ ≠ 0 := by
    by_cases hu : u₀ = 0
    · right; intro hv; exact hne (Prod.ext hu hv)
    · exact Or.inl hu
  let j₀ : Nat :=
    if u₀ = 0 then firstOneFuel q v₀
    else if v₀ = 0 then firstOneFuel q u₀
    else if firstOneFuel q u₀ ≤ firstOneFuel q v₀ then firstOneFuel q u₀ else firstOneFuel q v₀
  have hj₀_lt : j₀ < q := by
    dsimp only [j₀]
    split
    · rename_i hu
      have hv : v₀ ≠ 0 := by rcases hne_or with h | h; exact absurd hu h; exact h
      exact firstOneFuel_lt hv hv₀
    · rename_i hu
      split
      · exact firstOneFuel_lt hu hu₀
      · rename_i hv
        split
        · exact firstOneFuel_lt hu hu₀
        · exact firstOneFuel_lt hv hv₀
  have hlow_u : ∀ t, t < j₀ → u₀.testBit t = false := by
    intro t ht
    dsimp only [j₀] at ht
    split at ht
    · rename_i hu; subst hu; simp
    · rename_i hu
      split at ht
      · exact testBit_lt_firstOneFuel hu hu₀ ht
      · split at ht
        · exact testBit_lt_firstOneFuel hu hu₀ ht
        · exact testBit_lt_firstOneFuel hu hu₀ (by omega)
  have hlow_v : ∀ t, t < j₀ → v₀.testBit t = false := by
    intro t ht
    dsimp only [j₀] at ht
    split at ht
    · rename_i hu
      have hv : v₀ ≠ 0 := by rcases hne_or with h | h; exact absurd hu h; exact h
      exact testBit_lt_firstOneFuel hv hv₀ ht
    · split at ht
      · rename_i hv; subst hv; simp
      · rename_i hv
        split at ht
        · exact testBit_lt_firstOneFuel hv hv₀ (by omega)
        · exact testBit_lt_firstOneFuel hv hv₀ ht
  let u' := u₀ >>> j₀
  let v' := v₀ >>> j₀
  have hu_eq : u' <<< j₀ = u₀ := shiftRight_shiftLeft_eq_of_low_zero hlow_u
  have hv_eq : v' <<< j₀ = v₀ := shiftRight_shiftLeft_eq_of_low_zero hlow_v
  have hbit0_or : u'.testBit 0 = true ∨ v'.testBit 0 = true := by
    dsimp only [u', v', j₀]
    simp only [Nat.testBit_shiftRight, Nat.add_zero]
    split
    · rename_i hu
      have hv : v₀ ≠ 0 := by rcases hne_or with h | h; exact absurd hu h; exact h
      exact Or.inr (testBit_firstOneFuel hv hv₀)
    · rename_i hu
      split
      · exact Or.inl (testBit_firstOneFuel hu hu₀)
      · rename_i hv
        split
        · exact Or.inl (testBit_firstOneFuel hu hu₀)
        · exact Or.inr (testBit_firstOneFuel hv hv₀)
  have hwhite' : ∀ t, t < (q + d + 1) - j₀ →
      ((iterOpenPairStep t (u', v')).2).testBit 0 = false := by
    apply iterOpenPairStep_unshift_white_run j₀ (q + d + 1) u' v'
    simpa [hu_eq, hv_eq] using hwhite
  have hv'0 : v'.testBit 0 = false := hwhite' 0 (by omega)
  have hu'0 : u'.testBit 0 = true := by
    rcases hbit0_or with h | h
    · exact h
    · rw [hv'0] at h; cases h
  let j := q - j₀
  have hj1 : 1 ≤ j := by omega
  have hjq : j ≤ q := by omega
  have hu'_lt : u' < 2 ^ j := shiftRight_lt_two_pow_sub hu₀ (by omega)
  have hv'_lt : v' < 2 ^ j := shiftRight_lt_two_pow_sub hv₀ (by omega)
  have hfront_zero : ∀ t, t < d + 1 → (orb u'.testBit 0 j).testBit t = false := by
    intro t ht
    rw [orb_testBit_eq_iterOpenPairStep hwhite' j t (by omega)]
    exact Nat.testBit_lt_two_pow (iterOpenPairStep_lt_two_pow t (p := (u', v')) hu'_lt hv'_lt).2
  obtain ⟨t, ht_le, hset⟩ := hbound j hj1 hjq u'.testBit hu'0
  have h2 := hfront_zero t (by omega)
  rw [hset] at h2
  cases h2

/-- Explicit open-chain witness pair `(u', v') ∈ [0, 2 ^ j) ^ 2` constructed from depth `j ≥ 1`
and a center driver `c : Nat → Bool`: `u' := enc c j` and
`v' := enc (fun r => (orb c 0 r).testBit 0) j`. -/
def witnessPairOfDriver (j : Nat) (c : Nat → Bool) : Nat × Nat :=
  (enc c j, enc (fun r => (orb c 0 r).testBit 0) j)

/-- Range and non-vanishing bounds for `witnessPairOfDriver j c`. -/
theorem witnessPairOfDriver_bounds {j : Nat} (hj : 1 ≤ j) {c : Nat → Bool} (hc0 : c 0 = true) :
    (witnessPairOfDriver j c).1 < 2 ^ j ∧
    (witnessPairOfDriver j c).2 < 2 ^ j ∧
    witnessPairOfDriver j c ≠ (0, 0) := by
  unfold witnessPairOfDriver
  refine ⟨enc_lt c j, enc_lt _ j, ?_⟩
  intro hz
  injection hz with hu0 _
  have hb := congrArg (·.testBit 0) hu0
  rw [testBit_enc] at hb
  have h0j : 0 < j := by omega
  simp [h0j, hc0] at hb

private theorem witnessPair_diag_induction {j d : Nat} (hj : 1 ≤ j) {c : Nat → Bool}
    (hc0 : c 0 = true)
    (hwhite : ∀ t, t < d → (orb c 0 j).testBit t = false)
    (hset : (orb c 0 j).testBit d = true) :
    let p := witnessPairOfDriver j c
    ∀ k, k ≤ j →
      (∀ t, t < d + k →
        ((iterOpenPairStep t p).2).testBit (j - k) = (orb c 0 (j - k)).testBit t) ∧
      ((iterOpenPairStep (d + k) p).2).testBit (j - k) = !(orb c 0 (j - k)).testBit (d + k) := by
  intro p k
  have hbounds := witnessPairOfDriver_bounds hj hc0
  have hu'_lt : p.1 < 2 ^ j := hbounds.1
  have hv'_lt : p.2 < 2 ^ j := hbounds.2.1
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Nat.add_zero]
    constructor
    · intro t ht
      have hfalse := Nat.testBit_lt_two_pow (iterOpenPairStep_lt_two_pow t (p := p) hu'_lt hv'_lt).2
      rw [hfalse, hwhite t ht]
    · have hfalse := Nat.testBit_lt_two_pow (iterOpenPairStep_lt_two_pow d (p := p) hu'_lt hv'_lt).2
      rw [hfalse, hset]
      rfl
  | succ k ih =>
    intro hk
    obtain ⟨ih_lt, ih_eq⟩ := ih (by omega)
    let r := j - (k + 1)
    have hr_lt : r < j := by omega
    have hr1 : r + 1 = j - k := by omega
    have hu_r : p.1.testBit r = c r := by
      change (enc c j).testBit r = c r
      rw [testBit_enc]
      simp [hr_lt]
    have hrec : ∀ t, t ≤ d + k + 1 →
        (t < d + k + 1 → ((iterOpenPairStep t p).2).testBit r = (orb c 0 r).testBit t) ∧
        (t = d + k + 1 → ((iterOpenPairStep t p).2).testBit r = !(orb c 0 r).testBit t) := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t iht =>
        intro ht_le
        cases t with
        | zero =>
          constructor
          · intro _
            change (enc (fun i => (orb c 0 i).testBit 0) j).testBit r = (orb c 0 r).testBit 0
            rw [testBit_enc]
            simp [hr_lt]
          · intro heq; omega
        | succ m =>
          have hgm : ((iterOpenPairStep m p).2).testBit r = (orb c 0 r).testBit m :=
            (iht m (by omega) (by omega)).1 (by omega)
          have hprev_eq :
              (if m = 0 then p.1.testBit r else ((iterOpenPairStep (m - 1) p).2).testBit r) =
              (if m = 0 then c r else (orb c 0 r).testBit (m - 1)) := by
            cases m with
            | zero => simp [hu_r]
            | succ n =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              exact (iht n (by omega) (by omega)).1 (by omega)
          have hopen := openSeq_testBit_succ_col p.1 p.2 m r
          have hopen' : ((iterOpenPairStep (m + 1) p).2).testBit r =
              xor (((iterOpenPairStep m p).2).testBit (r + 1))
                ((orb c 0 r).testBit m ||
                  (if m = 0 then c r else (orb c 0 r).testBit (m - 1))) := by
            rw [hgm, hprev_eq] at hopen
            rw [hopen]
            cases (((iterOpenPairStep (m + 1) p).2).testBit r) <;>
              cases ((orb c 0 r).testBit m ||
                (if m = 0 then c r else (orb c 0 r).testBit (m - 1))) <;> rfl
          have htarg := orb_testBit_succ_step c r m
          have htarg' : (orb c 0 r).testBit (m + 1) =
              xor ((orb c 0 (r + 1)).testBit m)
                ((orb c 0 r).testBit m ||
                  (if m = 0 then c r else (orb c 0 r).testBit (m - 1))) := by
            rw [htarg]
            cases ((orb c 0 r).testBit (m + 1)) <;>
              cases ((orb c 0 r).testBit m ||
                (if m = 0 then c r else (orb c 0 r).testBit (m - 1))) <;> rfl
          constructor
          · intro hlt
            rw [hopen', hr1, ih_lt m (by omega), ← hr1, htarg']
          · intro heq
            have hm_eq : m = d + k := by omega
            subst hm_eq
            rw [hopen', hr1, ih_eq, ← hr1, htarg']
            cases ((orb c 0 (r + 1)).testBit (d + k)) <;>
              cases ((orb c 0 r).testBit (d + k) ||
                (if d + k = 0 then c r else (orb c 0 r).testBit (d + k - 1))) <;> rfl
    refine ⟨fun t ht => (hrec t (by omega)).1 (by omega),
      (hrec (d + (k + 1)) (by omega)).2 (by omega)⟩

/-- Constructive exact-run realization: whenever `orb c 0 j` has bit `d` set and all bits `< d`
clear, `witnessPairOfDriver j c` stays white at bit `0` for all `t < j + d` and hits `true` at
`t = j + d`. -/
theorem witnessPairOfDriver_exact_white_run {j d : Nat} (hj : 1 ≤ j) {c : Nat → Bool}
    (hc0 : c 0 = true)
    (hwhite : ∀ t, t < d → (orb c 0 j).testBit t = false)
    (hset : (orb c 0 j).testBit d = true) :
    let p := witnessPairOfDriver j c
    (∀ t, t < j + d → ((iterOpenPairStep t p).2).testBit 0 = false) ∧
    ((iterOpenPairStep (j + d) p).2).testBit 0 = true := by
  have hdiag := witnessPair_diag_induction hj hc0 hwhite hset j (Nat.le_refl j)
  simp only [Nat.sub_self, orb, Nat.zero_testBit, Bool.not_false] at hdiag
  dsimp only
  refine ⟨fun t ht => hdiag.1 t (by omega), ?_⟩
  rw [show j + d = d + j by omega]
  exact hdiag.2

/-- Constructive `q`-periodic driver/target first-disagreement witness at `t = q + d` whenever
depth `1 ≤ j ≤ q` and center driver `c` (`c 0 = true`) produce `orb c 0 j` with bit `d` set and
all bits `< d` clear. -/
theorem exists_periodic_driver_disagreement_of_driver {q j d : Nat}
    (hj : 1 ≤ j) (hjq : j ≤ q) {c : Nat → Bool} (hc0 : c 0 = true)
    (hwhite : ∀ t, t < d → (orb c 0 j).testBit t = false)
    (hset : (orb c 0 j).testBit d = true) :
    ∃ (c' τ : Nat → Bool),
      (∀ t, c' (t + q) = c' t) ∧
      (∀ t, τ (t + q) = τ t) ∧
      ((∃ t, c' t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ t, t < q + d → Rule30DrivenLeft.L c' (fun _ => false) t (-1) = τ t) ∧
      Rule30DrivenLeft.L c' (fun _ => false) (q + d) (-1) ≠ τ (q + d) := by
  obtain ⟨hu, hv, hne⟩ := witnessPairOfDriver_bounds hj hc0
  obtain ⟨hwhite_run, hblack_run⟩ := witnessPairOfDriver_exact_white_run hj hc0 hwhite hset
  have h := exists_periodic_driver_disagreement_of_open_witness (q₀ := j) (L := j + d)
    (a₀ := (witnessPairOfDriver j c).1) (b₀ := (witnessPairOfDriver j c).2)
    (by omega) hu hv hne hwhite_run hblack_run (q - j)
  simpa [show j + (q - j) = q by omega, show j + d + (q - j) = q + d by omega] using h

/-- Lower-bound refutation of `OpenWhiteCeiling q (q + d)` whenever some depth `1 ≤ j ≤ q` driver
`c` with `c 0 = true` has all bits `< d` of `orb c 0 j` equal to `false`. -/
theorem not_openWhiteCeiling_of_orb_surplus {q j d : Nat}
    (hj : 1 ≤ j) (hjq : j ≤ q) {c : Nat → Bool} (hc0 : c 0 = true)
    (hwhite : ∀ t, t < d → (orb c 0 j).testBit t = false) :
    ¬ OpenWhiteCeiling q (q + d) := by
  intro hceil
  have hceil_j : OpenWhiteCeiling j (j + d) := by
    have h := openWhiteCeiling_of_add (q := j) (M := j + d) (q - j)
    rw [show j + (q - j) = q by omega, show j + d + (q - j) = q + d by omega] at h
    exact h hceil
  have hne_orb : orb c 0 j ≠ 0 := orb_ne_zero hj hc0
  have hlt_orb : orb c 0 j < 2 ^ j := (orb_bounds hj hc0).2
  let d' := firstOneFuel j (orb c 0 j)
  have hset' : (orb c 0 j).testBit d' = true := testBit_firstOneFuel hne_orb hlt_orb
  have hwhite' : ∀ t, t < d' → (orb c 0 j).testBit t = false :=
    fun _ ht => testBit_lt_firstOneFuel hne_orb hlt_orb ht
  have hd_le : d ≤ d' := by
    apply Classical.byContradiction
    intro hlt
    have hf := hwhite d' (by omega)
    rw [hset'] at hf; cases hf
  obtain ⟨hu, hv, hne⟩ := witnessPairOfDriver_bounds hj hc0
  obtain ⟨hwhite_run, _⟩ := witnessPairOfDriver_exact_white_run hj hc0 hwhite' hset'
  exact hne (hceil_j _ _ hu hv (fun t ht => hwhite_run t (by omega)))

/-- Exact horizon-independent left-front duality: for every `q d : Nat`,
`OpenWhiteCeiling q (q + d + 1)` holds if and only if every driven left half-row `orb c 0 j`
(`1 ≤ j ≤ q`, `c 0 = true`) has a set bit at some index `t ≤ d`. -/
theorem openWhiteCeiling_iff_orb_surplus (q d : Nat) :
    OpenWhiteCeiling q (q + d + 1) ↔
      ∀ j, 1 ≤ j → j ≤ q → ∀ c : Nat → Bool, c 0 = true →
        ∃ t, t ≤ d ∧ (orb c 0 j).testBit t = true := by
  constructor
  · intro hceil j hj1 hjq c hc0
    apply Classical.byContradiction
    intro hno
    have hwhite : ∀ t, t < d + 1 → (orb c 0 j).testBit t = false := by
      intro t ht
      cases htb : (orb c 0 j).testBit t with
      | false => rfl
      | true => exact absurd ⟨t, by omega, htb⟩ hno
    exact not_openWhiteCeiling_of_orb_surplus hj1 hjq hc0 hwhite
      (by simpa [Nat.add_assoc] using hceil)
  · exact openWhiteCeiling_of_orb_bound

/-! ### Section 3: Membership-preserving layer evaluator and exact plateaus through `q = 39` -/

private def sortDedup (xs : List Nat) : List Nat :=
  mergeAllAux 16 (xs.map fun x => [x])

private theorem mem_sortDedup (xs : List Nat) (z : Nat) : z ∈ sortDedup xs ↔ z ∈ xs := by
  unfold sortDedup
  rw [mem_mergeAllAux_iff]
  constructor
  · rintro ⟨r, hr, hz⟩
    rw [List.mem_map] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    simp only [List.mem_singleton] at hz
    rwa [hz]
  · intro hz
    exact ⟨[z], List.mem_map.mpr ⟨z, hz, rfl⟩, List.mem_singleton.mpr rfl⟩

private theorem L_false_eq_div_mul (x : Nat) :
    L false x = (x / 2) ^^^ (x ||| (x * 2)) := by
  unfold L
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  simp

private theorem L_true_eq_flipBit0_of_even {x : Nat} (h : x.testBit 0 = false) :
    L true x = if (L false x) % 2 = 0 then L false x + 1 else L false x - 1 := by
  have hs0 : (L false x).testBit 0 = x.testBit 1 := by
    rw [testBit_L, h]
    cases x.testBit 1 <;> rfl
  have hmod : (L false x).testBit 0 = decide ((L false x) % 2 = 1) := by
    rw [Nat.testBit_zero]
  have hsucc : ∀ k, (L true x).testBit (k + 1) = (L false x).testBit (k + 1) := by
    intro k
    rw [testBit_L, testBit_L]
    rfl
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases hse : (L false x) % 2 = 0
  · simp only [hse, ↓reduceIte]
    have hs0f : (L false x).testBit 0 = false := by rw [hmod, hse]; decide
    cases t with
    | zero =>
      rw [testBit_L, ← hs0, hs0f, Nat.testBit_zero]
      have h1 : (L false x + 1) % 2 = 1 := by omega
      simp [rn, h1]
    | succ k =>
      rw [hsucc k, Nat.testBit_succ, Nat.testBit_succ]
      congr 1; omega
  · simp only [hse, ↓reduceIte]
    have hs1 : (L false x) % 2 = 1 := by omega
    have hs0t : (L false x).testBit 0 = true := by rw [hmod, hs1]; decide
    cases t with
    | zero =>
      rw [testBit_L, ← hs0, hs0t, Nat.testBit_zero]
      have h0 : (L false x - 1) % 2 = 0 := by omega
      simp [rn, h0]
    | succ k =>
      rw [hsucc k, Nat.testBit_succ, Nat.testBit_succ]
      congr 1; omega

private def nextFrontLayer (xs : List Nat) : List Nat :=
  sortDedup (xs.foldl (fun acc x =>
    let s := (x / 2) ^^^ (x ||| (x * 2))
    match Nat.beq (x % 2) 1 with
    | true => s :: acc
    | false =>
      (match Nat.beq (s % 2) 0 with | true => s + 1 | false => s - 1) :: s :: acc) [])

private def frontLayer : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | j + 2 => nextFrontLayer (frontLayer (j + 1))

private theorem mem_foldl_nextFront : ∀ (xs acc : List Nat) (y : Nat),
    y ∈ xs.foldl (fun acc x =>
      let s := (x / 2) ^^^ (x ||| (x * 2))
      match Nat.beq (x % 2) 1 with
      | true => s :: acc
      | false =>
        (match Nat.beq (s % 2) 0 with | true => s + 1 | false => s - 1) :: s :: acc) acc ↔
      y ∈ acc ∨ ∃ x ∈ xs, y = L false x ∨ y = L true x
  | [], acc, y => by simp
  | x :: xs, acc, y => by
    simp only [List.foldl_cons]
    rw [mem_foldl_nextFront xs _ y, ← L_false_eq_div_mul x]
    cases hodd : Nat.beq (x % 2) 1 with
    | true =>
      have hx1 : x % 2 = 1 := Nat.eq_of_beq_eq_true hodd
      have htb : x.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hx1]
      have hsf : L true x = L false x := L_eq_L_false true x (fun _ => htb)
      simp only [List.mem_cons, exists_eq_or_imp, hsf]
      constructor
      · rintro ((rfl | h) | h)
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | (rfl | rfl) | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
    | false =>
      have hx0 : x % 2 = 0 := by
        have hne : x % 2 ≠ 1 := Nat.ne_of_beq_eq_false hodd
        omega
      have htb : x.testBit 0 = false := by rw [Nat.testBit_zero]; simp [hx0]
      have hsf := L_true_eq_flipBit0_of_even htb
      have hflip : (match Nat.beq (L false x % 2) 0 with
          | true => L false x + 1 | false => L false x - 1) = L true x := by
        rw [hsf]
        cases h0 : Nat.beq (L false x % 2) 0 with
        | true => simp [Nat.eq_of_beq_eq_true h0]
        | false => simp [Nat.ne_of_beq_eq_false h0]
      rw [hflip]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((rfl | rfl | h) | h)
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | (rfl | rfl) | h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h

private theorem mem_nextFrontLayer (xs : List Nat) (y : Nat) :
    y ∈ nextFrontLayer xs ↔ ∃ x ∈ xs, y = L false x ∨ y = L true x := by
  unfold nextFrontLayer
  rw [mem_sortDedup, mem_foldl_nextFront]
  simp

private theorem mem_frontLayer_iff : ∀ {j : Nat}, 1 ≤ j → ∀ y : Nat,
    y ∈ frontLayer j ↔ ∃ c : Nat → Bool, c 0 = true ∧ orb c 0 j = y := by
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  clear hj
  induction k with
  | zero =>
    intro y
    constructor
    · intro hy
      simp only [frontLayer, List.mem_singleton] at hy
      subst hy
      exact ⟨fun _ => true, rfl, rfl⟩
    · rintro ⟨c, hc0, rfl⟩
      have h1 : orb c 0 1 = 1 := by change L (c 0) 0 = 1; rw [hc0]; rfl
      simp [frontLayer, h1]
  | succ k ih =>
    intro y
    change y ∈ nextFrontLayer (frontLayer (k + 1)) ↔ _
    rw [mem_nextFrontLayer]
    constructor
    · rintro ⟨x, hx, hstep⟩
      obtain ⟨c, hc0, rfl⟩ := (ih x).mp hx
      rcases hstep with rfl | rfl
      · refine ⟨fun i => if i = k + 1 then false else c i, ?_, ?_⟩
        · simp [hc0]
        · rw [orb_succ]
          have hcongr : orb (fun i => if i = k + 1 then false else c i) 0 (k + 1) =
              orb c 0 (k + 1) := by
            apply orb_congr_driver
            intro r hr
            have hne : r ≠ k + 1 := by omega
            simp [hne]
          rw [hcongr]
          simp
      · refine ⟨fun i => if i = k + 1 then true else c i, ?_, ?_⟩
        · simp [hc0]
        · rw [orb_succ]
          have hcongr : orb (fun i => if i = k + 1 then true else c i) 0 (k + 1) =
              orb c 0 (k + 1) := by
            apply orb_congr_driver
            intro r hr
            have hne : r ≠ k + 1 := by omega
            simp [hne]
          rw [hcongr]
          simp
    · rintro ⟨c, hc0, rfl⟩
      refine ⟨orb c 0 (k + 1), (ih _).mpr ⟨c, hc0, rfl⟩, ?_⟩
      rw [orb_succ]
      cases c (k + 1)
      · exact Or.inl rfl
      · exact Or.inr rfl

private def maxFirstOne (j : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => Nat.max acc (firstOneFuel j x)) 0

private theorem nat_max_eq_ite (a b : Nat) : Nat.max a b = if a ≤ b then b else a := by
  unfold Nat.max
  exact rfl

private theorem foldl_maxFirstOne_spec (j : Nat) :
    ∀ (xs : List Nat) (init : Nat),
      (init ≤ xs.foldl (fun acc x => Nat.max acc (firstOneFuel j x)) init) ∧
      (∀ x ∈ xs, firstOneFuel j x ≤ xs.foldl (fun acc x => Nat.max acc (firstOneFuel j x)) init) ∧
      (xs.foldl (fun acc x => Nat.max acc (firstOneFuel j x)) init = init ∨
        ∃ x ∈ xs, firstOneFuel j x = xs.foldl (fun acc x => Nat.max acc (firstOneFuel j x)) init)
  | [], init => ⟨Nat.le_refl _, fun _ h => by simp at h, Or.inl rfl⟩
  | x :: xs, init => by
    simp only [List.foldl_cons]
    rw [nat_max_eq_ite]
    by_cases hle : init ≤ firstOneFuel j x
    · simp only [hle, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := foldl_maxFirstOne_spec j xs (firstOneFuel j x)
      refine ⟨by omega, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact h1
        · exact h2 y hy'
      · rcases h3 with hEq | ⟨y, hy, hEq⟩
        · exact Or.inr ⟨x, List.mem_cons_self .., hEq.symm⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hEq⟩
    · simp only [hle, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := foldl_maxFirstOne_spec j xs init
      refine ⟨h1, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact h2 y hy'
      · rcases h3 with hEq | ⟨y, hy, hEq⟩
        · exact Or.inl hEq
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hEq⟩

private theorem maxFirstOne_frontLayer_spec {j : Nat} (hj : 1 ≤ j) :
    (∀ x ∈ frontLayer j, firstOneFuel j x ≤ maxFirstOne j (frontLayer j)) ∧
    (∃ x ∈ frontLayer j, firstOneFuel j x = maxFirstOne j (frontLayer j)) := by
  obtain ⟨_, hle, hhit⟩ := foldl_maxFirstOne_spec j (frontLayer j) 0
  refine ⟨hle, ?_⟩
  rcases hhit with hzero | hmem
  · have hne : orb (fun _ => true) 0 j ∈ frontLayer j :=
      (mem_frontLayer_iff hj _).mpr ⟨fun _ => true, rfl, rfl⟩
    have h0 := hle _ hne
    change firstOneFuel j (orb (fun _ => true) 0 j) ≤ maxFirstOne j (frontLayer j) at h0
    change maxFirstOne j (frontLayer j) = 0 at hzero
    exact ⟨orb (fun _ => true) 0 j, hne, by omega⟩
  · exact hmem

private def maxFrontSurplusLoop : Nat → Nat → List Nat → Nat → List Nat → List Nat
  | 0, _, _, _, acc => acc.reverse
  | 1, j, layer, curMax, acc => (Nat.max curMax (maxFirstOne j layer) :: acc).reverse
  | rem + 1, j, layer, curMax, acc =>
    let m := Nat.max curMax (maxFirstOne j layer)
    maxFrontSurplusLoop rem (j + 1) (nextFrontLayer layer) m (m :: acc)

private def maxFrontSurplusList (Q : Nat) : List Nat :=
  maxFrontSurplusLoop Q 1 [1] 0 []

private def frontMaxBound (q S : Nat) : Prop :=
  (∀ j, 1 ≤ j → j ≤ q → ∀ x ∈ frontLayer j, firstOneFuel j x ≤ S) ∧
  (∃ j, 1 ≤ j ∧ j ≤ q ∧ ∃ x ∈ frontLayer j, firstOneFuel j x = S)

private theorem frontMaxBound_one :
    frontMaxBound 1 (Nat.max 0 (maxFirstOne 1 (frontLayer 1))) := by
  rw [nat_max_eq_ite]
  simp only [Nat.zero_le, ↓reduceIte]
  obtain ⟨hle, x, hx, hEq⟩ := maxFirstOne_frontLayer_spec (j := 1) (Nat.le_refl 1)
  refine ⟨fun j hj1 hj2 => ?_, ⟨1, Nat.le_refl 1, Nat.le_refl 1, x, hx, hEq⟩⟩
  have hjeq : j = 1 := by omega
  subst hjeq
  exact hle

private theorem frontMaxBound_succ {j curMax : Nat} (hj : 1 ≤ j)
    (hprev : frontMaxBound j curMax) :
    frontMaxBound (j + 1) (Nat.max curMax (maxFirstOne (j + 1) (frontLayer (j + 1)))) := by
  rw [nat_max_eq_ite]
  obtain ⟨hle_new, x_new, hx_new, hEq_new⟩ := maxFirstOne_frontLayer_spec (j := j + 1) (by omega)
  constructor
  · intro r hr1 hr2 x hx
    by_cases hlast : r = j + 1
    · subst hlast
      have := hle_new x hx
      split <;> omega
    · have := hprev.1 r hr1 (by omega) x hx
      split <;> omega
  · by_cases hle : curMax ≤ maxFirstOne (j + 1) (frontLayer (j + 1))
    · simp only [hle, ↓reduceIte]
      exact ⟨j + 1, by omega, Nat.le_refl _, x_new, hx_new, hEq_new⟩
    · simp only [hle, ↓reduceIte]
      obtain ⟨r, hr1, hr2, x, hx, hEq⟩ := hprev.2
      exact ⟨r, hr1, by omega, x, hx, hEq⟩

private theorem maxFrontSurplusLoop_spec :
    ∀ (rem j curMax : Nat) (acc : List Nat),
      1 ≤ j →
      acc.length = j - 1 →
      (∀ idx S, acc.reverse[idx]? = some S → frontMaxBound (idx + 1) S) →
      (j = 1 ∧ curMax = 0 ∨ 2 ≤ j ∧ frontMaxBound (j - 1) curMax) →
      let out := maxFrontSurplusLoop rem j (frontLayer j) curMax acc
      out.length = (j - 1) + rem ∧
      (∀ idx S, out[idx]? = some S → frontMaxBound (idx + 1) S) := by
  intro rem
  induction rem with
  | zero =>
    intro j curMax acc _ hlen hacc _
    simp only [maxFrontSurplusLoop, List.length_reverse, Nat.add_zero]
    exact ⟨hlen, hacc⟩
  | succ rem ih =>
    intro j curMax acc hj hlen hacc hcur
    have hbound_j : frontMaxBound j (Nat.max curMax (maxFirstOne j (frontLayer j))) := by
      rcases hcur with ⟨rfl, rfl⟩ | ⟨hj2, hprev⟩
      · exact frontMaxBound_one
      · have h := frontMaxBound_succ (j := j - 1) (curMax := curMax) (by omega) hprev
        rwa [show j - 1 + 1 = j by omega] at h
    have hacc' : ∀ idx S,
        (Nat.max curMax (maxFirstOne j (frontLayer j)) :: acc).reverse[idx]? = some S →
        frontMaxBound (idx + 1) S := by
      intro idx S hget
      rw [List.reverse_cons] at hget
      by_cases hlt : idx < acc.reverse.length
      · rw [List.getElem?_append_left hlt] at hget
        exact hacc idx S hget
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
        have hidx : idx - acc.reverse.length = 0 := by
          cases hd : idx - acc.reverse.length with
          | zero => rfl
          | succ k => rw [hd] at hget; simp at hget
        rw [hidx] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have heq_j : idx + 1 = j := by rw [List.length_reverse, hlen] at hlt hidx; omega
        rwa [heq_j]
    cases rem with
    | zero =>
      change ((Nat.max curMax (maxFirstOne j (frontLayer j)) :: acc).reverse).length =
        j - 1 + 1 ∧ _
      refine ⟨by simp [hlen], hacc'⟩
    | succ rem' =>
      have hlayer : nextFrontLayer (frontLayer j) = frontLayer (j + 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rfl
      have hstep : maxFrontSurplusLoop (rem' + 2) j (frontLayer j) curMax acc =
          maxFrontSurplusLoop (rem' + 1) (j + 1) (frontLayer (j + 1))
            (Nat.max curMax (maxFirstOne j (frontLayer j)))
            (Nat.max curMax (maxFirstOne j (frontLayer j)) :: acc) := by
        change maxFrontSurplusLoop (rem' + 1) (j + 1) (nextFrontLayer (frontLayer j)) _ _ = _
        rw [hlayer]
      dsimp only
      rw [hstep]
      have hrec := ih (j + 1) (Nat.max curMax (maxFirstOne j (frontLayer j)))
        (Nat.max curMax (maxFirstOne j (frontLayer j)) :: acc)
        (by omega) (by simp [hlen]; omega) hacc' (Or.inr ⟨by omega, by simpa using hbound_j⟩)
      exact ⟨by omega, hrec.2⟩

private theorem maxFrontSurplusList_frontMaxBound {Q : Nat} {Ss : List Nat}
    (hSs : maxFrontSurplusList Q = Ss) {q S : Nat}
    (hq1 : 1 ≤ q) (hget : Ss[q - 1]? = some S) :
    frontMaxBound q S := by
  have hspec := maxFrontSurplusLoop_spec Q 1 0 [] (Nat.le_refl 1) rfl
    (fun _ _ h => by simp at h) (Or.inl ⟨rfl, rfl⟩)
  change (maxFrontSurplusList Q).length = 0 + Q ∧
    (∀ idx S, (maxFrontSurplusList Q)[idx]? = some S → frontMaxBound (idx + 1) S) at hspec
  rw [hSs] at hspec
  have hfb := hspec.2 (q - 1) S hget
  rwa [show q - 1 + 1 = q by omega] at hfb

private theorem lower_bound_of_surplusList {Q : Nat} {Ss : List Nat}
    (hSs : maxFrontSurplusList Q = Ss) {q₀ q S : Nat}
    (hq₀ : 1 ≤ q₀) (hle : q₀ ≤ q) (hget : Ss[q₀ - 1]? = some S) :
    ¬ OpenWhiteCeiling q (q + S) ∧
    ∃ (c τ : Nat → Bool),
      (∀ t, c (t + q) = c t) ∧
      (∀ t, τ (t + q) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ t, t < q + S → Rule30DrivenLeft.L c (fun _ => false) t (-1) = τ t) ∧
      Rule30DrivenLeft.L c (fun _ => false) (q + S) (-1) ≠ τ (q + S) := by
  have hfb := maxFrontSurplusList_frontMaxBound hSs hq₀ hget
  obtain ⟨j, hj1, hjq₀, x, hx, hx_eq⟩ := hfb.2
  obtain ⟨c, hc0, rfl⟩ := (mem_frontLayer_iff hj1 x).mp hx
  have hjq : j ≤ q := by omega
  have hne : orb c 0 j ≠ 0 := orb_ne_zero hj1 hc0
  have hlt : orb c 0 j < 2 ^ j := (orb_bounds hj1 hc0).2
  have hset : (orb c 0 j).testBit S = true := by
    rw [← hx_eq]
    exact testBit_firstOneFuel hne hlt
  have hwhite : ∀ t, t < S → (orb c 0 j).testBit t = false := by
    intro t ht
    rw [← hx_eq] at ht
    exact testBit_lt_firstOneFuel hne hlt ht
  exact ⟨not_openWhiteCeiling_of_orb_surplus hj1 hjq hc0 hwhite,
    exists_periodic_driver_disagreement_of_driver hj1 hjq hc0 hwhite hset⟩

private theorem exact_openWhiteCeiling_of_surplusList {Q : Nat} {Ss : List Nat}
    (hSs : maxFrontSurplusList Q = Ss) {q S : Nat}
    (hq1 : 1 ≤ q) (hget : Ss[q - 1]? = some S) :
    OpenWhiteCeiling q (q + S + 1) ∧ ¬ OpenWhiteCeiling q (q + S) := by
  have hfb := maxFrontSurplusList_frontMaxBound hSs hq1 hget
  have hupper : OpenWhiteCeiling q (q + S + 1) := by
    apply openWhiteCeiling_of_orb_bound
    intro j hj1 hjq c hc0
    have hle := hfb.1 j hj1 hjq (orb c 0 j) ((mem_frontLayer_iff hj1 _).mpr ⟨c, hc0, rfl⟩)
    exact ⟨firstOneFuel j (orb c 0 j), hle,
      testBit_firstOneFuel (orb_ne_zero hj1 hc0) (orb_bounds hj1 hc0).2⟩
  exact ⟨hupper, (lower_bound_of_surplusList hSs hq1 (Nat.le_refl q) hget).1⟩

/-- Cumulative left-front surplus values `S_1, ..., S_39` for periods `q = 1 .. 39`. -/
def frontSurplus39 : List Nat :=
  [0, 0, 1, 2, 2, 2, 2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5,
   6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
   7, 8, 8, 8, 8, 8, 9, 10, 11]

private theorem maxFrontSurplusList_thirty_nine :
    maxFrontSurplusList 39 = frontSurplus39 := by
  decide +kernel

/-- Exact open-chain ceiling for every period `1 ≤ q ≤ 39` indexed in `frontSurplus39`:
`OpenWhiteCeiling q (q + S + 1) ∧ ¬ OpenWhiteCeiling q (q + S)`. -/
theorem exact_openWhiteCeiling_le_thirtynine {q S : Nat}
    (hq1 : 1 ≤ q) (hget : frontSurplus39[q - 1]? = some S) :
    OpenWhiteCeiling q (q + S + 1) ∧ ¬ OpenWhiteCeiling q (q + S) :=
  exact_openWhiteCeiling_of_surplusList maxFrontSurplusList_thirty_nine hq1 hget

/-- Universal lower-bound and witness lift from any entry `frontSurplus39[q₀ - 1]? = some S`:
for every `q ≥ q₀`, `¬ OpenWhiteCeiling q (q + S)` and there exists a `q`-periodic driver/target
pair agreeing on `t < q + S` and first disagreeing at `t = q + S`. -/
theorem lower_bound_le_thirtynine {q₀ q S : Nat}
    (hq₀ : 1 ≤ q₀) (hle : q₀ ≤ q) (hget : frontSurplus39[q₀ - 1]? = some S) :
    ¬ OpenWhiteCeiling q (q + S) ∧
    ∃ (c τ : Nat → Bool),
      (∀ t, c (t + q) = c t) ∧
      (∀ t, τ (t + q) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ t, t < q + S → Rule30DrivenLeft.L c (fun _ => false) t (-1) = τ t) ∧
      Rule30DrivenLeft.L c (fun _ => false) (q + S) (-1) ≠ τ (q + S) :=
  lower_bound_of_surplusList maxFrontSurplusList_thirty_nine hq₀ hle hget

/-- Universal top-quotient ceiling lift from any table entry `frontSurplus39[s - 1]? = some S`:
for every `q ≥ s`, `OpenWhiteCeiling q (2 * q - s + S + 1)` (containing `2 * q - 2` at `s = 5`,
`2 * q - 8` at `s = 14`, and `2 * q - 27` at `s = 36`). -/
theorem openWhiteCeiling_lift_le_thirtynine {s q S : Nat}
    (hs1 : 1 ≤ s) (hsq : s ≤ q) (hget : frontSurplus39[s - 1]? = some S) :
    OpenWhiteCeiling q (2 * q - s + S + 1) := by
  have hs : OpenWhiteCeiling s (s + S + 1) :=
    (exact_openWhiteCeiling_le_thirtynine hs1 hget).1
  have h := openWhiteCeiling_lift hsq hs
  rwa [show 2 * (q - s) + (s + S + 1) = 2 * q - s + S + 1 by omega] at h

/-- Concrete `q ≥ 36` bounded-support disagreement deadline `t < W + (2 * q - 27)` instantiated
from `openWhiteCeiling_lift_le_thirtynine` at `s = 36` (`S = 8`). -/
theorem periodic_target_disagreement_lt_add_sub_twentyseven
    (q : Nat) (hq : 36 ≤ q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W : Nat) (s : Int → Bool) (hs : ∀ p : Int, p < -(W : Int) → s p = false) :
    ∃ t, t < W + (2 * q - 27) ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) := by
  have hceil : OpenWhiteCeiling q (2 * q - 27) := by
    have h := openWhiteCeiling_lift_le_thirtynine (s := 36) (S := 8) (by decide) hq rfl
    rwa [show 2 * q - 36 + 8 + 1 = 2 * q - 27 by omega] at h
  exact periodic_target_disagreement_lt_add_of_openWhiteCeiling (by omega)
    hceil c τ hc hτ hne φ W s hs

end Rule30SidewaysLeftFrontDuality
end Ruliology.CellularAutomata
