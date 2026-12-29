module

public import Ruliology.CellularAutomata.Rule30DrivenLeft
public import Ruliology.CellularAutomata.Rule30PeriodTwoLadder
public import Ruliology.CellularAutomata.Rule30Popcount

/-!
# Rule 30: arbitrary-driver left-half inversion, first disagreement, and weight-escape equivalence

This module extends the natural-number driven-left model of `Rule30PeriodTwoLadder` (`L`, `orb`,
`tr`, `startOf`, `enc`), the driven half-line `Rule30DrivenLeft.L`, and `Rule30Popcount.popcount`
to arbitrary boundary drivers `c : Nat → Bool`:

1. Arbitrary-driver bridge between `Rule30PeriodTwoLadder.orb` / `tr` and `Rule30DrivenLeft.L`.
   * `orb_eq_L` extends `Rule30PeriodTwoLadder.orb_zero_eq_L` from `fun _ => false` to every
     boundary driver `c : Nat → Bool`, and `tr_eq_L_col_m1` identifies `tr c X t` with
     `Rule30DrivenLeft.L c (startOf X) t (-1)`.
   * `startOf_enc_eq` and `L_col_m1_eq_tr_enc` bridge finite-prefix packings
     `enc (fun i => s (-1 - (i : Int))) M` of any left configuration `s : Int → Bool` to `tr c`
     via `Rule30DrivenLeft.light_cone`.

2. Arbitrary-driver constructive inverse (`traceCode`, `seedOfSeq`, `seedOfTrace`), prefix
   consistency, and exact first disagreement.
   * For every driver `c` and horizon `W`, `traceCode c W` and `seedOfTrace c W` form a two-sided
     bijection between `{X | X < 2 ^ W}` and length-`W` column-`-1` traces (`seedOfTrace_traceCode`,
     `traceCode_seedOfTrace`, `traceCode_inj`, `seedOfTrace_lt`), built directly on
     `Rule30PeriodTwoLadder.orb_agree`, `tr_flip`, and `tr_flip_lt`.
   * `seedOfSeq_prefix_consistent` and `seedOfTrace_prefix_consistent`: truncating a reconstructed
     seed modulo `2 ^ W` recovers the `W`-step seed.
   * `seedOfSeq_first_disagreement` and `seedOfTrace_first_disagreement`: if
     `S = seedOfSeq c (W + Δ) τ` has bits `W, ..., W + r - 1` equal to `false` and bit `W + r`
     equal to `true` (`r < Δ`), then the `W`-bit prefix seed `seedOfSeq c W τ` matches `τ` for
     all `t < W + r` and disagrees at `t = W + r`.

3. Finite-weight left configurations and arbitrary-driver `popcount` escape equivalence.
   * Every left configuration satisfying `HasAtMostBlack B s` is finitely supported
     (`finSupp_of_hasAtMostBlack`) and satisfies `popcount_enc_le`:
     `popcount (enc (fun i => s (-1 - (i : Int))) M) ≤ B`.
   * `exists_seed_popcount_le_iff`: for any driver `c`, infinite target `τ : Nat → Bool`, and
     budget `B`, there exists `X : Nat` with `popcount X ≤ B` realizing `τ` at every tick iff
     `popcount (seedOfSeq c H τ) ≤ B` for every `H : Nat`.
   * `no_finite_seed_iff_weight_escape`: for any driver `c` and prefix-closed trace predicate
     `P : List Bool → Bool`, no finite seed `X : Nat` satisfies `P` at all horizons iff for every
     weight budget `B : Nat` there exists a horizon `H : Nat` such that every `P`-accepted
     length-`H` trace `z` satisfies `B < popcount (seedOfTrace c H z)`. This is the
     arbitrary-driver `orb`/`tr` formulation alongside `exists_seed_popcount_le_iff` and
     `seedOfSeq_first_disagreement`, extending the white-driver (`c = false`) local-test case
     `Rule30SparseEscape.noSeed_iff_uniform` (2026-12-18).

The theorems hold for every boundary driver `c`, horizon `W`, and weight budget `B`. Full `Q01`,
`Q01Gap`, `C3s001`, `C3w w011`, `Left001`, `Left011`, eventual periods `2` and `3`, and the Rule 30
Prize problems remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30DrivenLeftWeightEscape

open Rule30PeriodTwoLadder
open Rule30Popcount

/-! ### Section 1: Arbitrary-driver bridge (`Rule30PeriodTwoLadder.orb` / `tr` ↔ `Rule30DrivenLeft.L`) -/

/-- For every boundary driver `c : Nat → Bool` and finite left seed `X : Nat`, cell `p < 0` of
`Rule30DrivenLeft.L c (startOf X) t` equals bit `(-1 - p).toNat` of `orb c X t`
(extending `Rule30PeriodTwoLadder.orb_zero_eq_L` from `fun _ => false` to arbitrary `c`). -/
theorem orb_eq_L (c : Nat → Bool) (X : Nat) :
    ∀ (t : Nat) (p : Int), p < 0 →
      Rule30DrivenLeft.L c (startOf X) t p = (orb c X t).testBit (-1 - p).toNat := by
  intro t
  induction t with
  | zero => intro p hp; simp [Rule30DrivenLeft.L_zero hp, startOf, hp, orb]
  | succ t ih =>
    intro p hp
    rw [Rule30DrivenLeft.L_succ hp, ih (p - 1) (by omega), orb_succ, testBit_L, ih p hp,
      show (-1 - (p - 1)).toNat = (-1 - p).toNat + 1 by omega]
    unfold Rule30Jen.rule
    by_cases hp1 : p = -1
    · subst hp1
      rw [show (-1 : Int) + 1 = 0 by omega, Rule30DrivenLeft.L_col0]
      simp [rn]
    · rw [ih (p + 1) (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, (-1 - p).toNat = k + 1 := ⟨(-1 - p).toNat - 1, by omega⟩
      rw [hk, show (-1 - (p + 1)).toNat = k by omega]
      rfl

/-- Column `-1` of `Rule30DrivenLeft.L c (startOf X)` equals `tr c X` at every tick `t`. -/
theorem tr_eq_L_col_m1 (c : Nat → Bool) (X t : Nat) :
    tr c X t = Rule30DrivenLeft.L c (startOf X) t (-1) := by
  unfold tr
  have h := orb_eq_L c X t (-1) (by omega)
  simpa using h.symm

/-- Packing a left configuration `s` supported on `-M, ..., -1` via `enc` and lifting back via
`startOf` recovers `s` on every `p < 0`. -/
theorem startOf_enc_eq {s : Int → Bool} {M : Nat}
    (hsupp : ∀ p : Int, p < -(M : Int) → s p = false) :
    ∀ p : Int, p < 0 → startOf (enc (fun i => s (-1 - (i : Int))) M) p = s p := by
  intro p hp
  simp only [startOf, ite_eq_left hp, testBit_enc]
  have hp_eq : -1 - ((-1 - p).toNat : Int) = p := by omega
  rw [hp_eq]
  by_cases hlt : (-1 - p).toNat < M
  · simp [hlt]
  · simp [hlt, hsupp p (by omega)]

/-- By `Rule30DrivenLeft.light_cone`, for every `t < M`, column `-1` of `Rule30DrivenLeft.L c s`
at step `t` equals `tr c (enc (fun i => s (-1 - (i : Int))) M) t`. -/
theorem L_col_m1_eq_tr_enc (c : Nat → Bool) (s : Int → Bool) {M t : Nat} (ht : t < M) :
    Rule30DrivenLeft.L c s t (-1) = tr c (enc (fun i => s (-1 - (i : Int))) M) t := by
  rw [tr_eq_L_col_m1]
  apply Rule30DrivenLeft.light_cone (k := t) _ t (Nat.le_refl t) (-1) (by omega) (by omega)
  intro p hp1 hp2
  simp only [startOf, ite_eq_left hp2, testBit_enc]
  have hlt : (-1 - p).toNat < M := by omega
  have hp_eq : -1 - ((-1 - p).toNat : Int) = p := by omega
  rw [hp_eq]
  simp [hlt]

/-! ### Section 2: Arbitrary-driver inverse, prefix consistency, and exact first disagreement -/

private theorem tr_congr (c : Nat → Bool) {t X₁ X₂ : Nat}
    (h : ∀ i, i < t + 1 → X₁.testBit i = X₂.testBit i) :
    tr c X₁ t = tr c X₂ t :=
  orb_agree c t (t + 1) h 0 (by omega)

private theorem tr_mod_eq (c : Nat → Bool) (W t X : Nat) (ht : t < W) :
    tr c (X % 2 ^ W) t = tr c X t :=
  orb_agree c t W (fun i hi => by rw [Nat.testBit_mod_two_pow]; simp [hi]) 0 (by omega)

private theorem tr_flip_of_false (c : Nat → Bool) {j X₁ X₂ : Nat}
    (hlow : ∀ i, i < j → X₁.testBit i = X₂.testBit i)
    (hb1 : X₁.testBit j = false) (hb2 : X₂.testBit j = true) :
    tr c X₂ j = !tr c X₁ j := by
  have hmod1 : tr c (X₁ % 2 ^ j) j = tr c X₁ j := by
    apply tr_congr
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    by_cases hij : i < j
    · simp [hij]
    · have hjeq : i = j := by omega
      subst hjeq
      simp [hb1]
  have hmod2 : tr c X₂ j = tr c (2 ^ j + X₁ % 2 ^ j) j := by
    apply tr_congr
    intro i hi
    by_cases hij : i < j
    · rw [Nat.testBit_two_pow_add_gt hij, Nat.testBit_mod_two_pow]
      simp [hij, hlow i hij]
    · have hjeq : i = j := by omega
      subst hjeq
      rw [Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow (Nat.mod_lt X₁ (Nat.two_pow_pos _)), hb2]
      rfl
  rw [hmod2, tr_flip, hmod1]

/-- The length-`W` column-`-1` trace of seed `X` under driver `c`. -/
def traceCode (c : Nat → Bool) (W X : Nat) : List Bool :=
  (List.range W).map (tr c X)

private theorem traceCode_length (c : Nat → Bool) (W X : Nat) :
    (traceCode c W X).length = W := by
  simp [traceCode]

private theorem traceCode_getD (c : Nat → Bool) (W X t : Nat) (ht : t < W) :
    (traceCode c W X).getD t false = tr c X t := by
  simp only [traceCode, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
    Option.map_some, Option.getD_some]

/-- The unique seed `< 2 ^ W` whose first `W` column-`-1` bits match `τ : Nat → Bool` under
driver `c`. -/
def seedOfSeq (c : Nat → Bool) : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | W + 1, τ =>
    let y := seedOfSeq c W τ
    if tr c y W == τ W then y else 2 ^ W + y

/-- The unique seed `< 2 ^ W` realizing a length-`W` trace `z : List Bool` under driver `c`. -/
def seedOfTrace (c : Nat → Bool) (W : Nat) (z : List Bool) : Nat :=
  seedOfSeq c W (fun t => z.getD t false)

theorem seedOfSeq_lt (c : Nat → Bool) : ∀ W τ, seedOfSeq c W τ < 2 ^ W
  | 0, _ => by simp [seedOfSeq]
  | W + 1, τ => by
    unfold seedOfSeq
    dsimp only
    have hlt := seedOfSeq_lt c W τ
    split <;> rw [Nat.pow_succ] <;> omega

theorem seedOfTrace_lt (c : Nat → Bool) (W : Nat) (z : List Bool) :
    seedOfTrace c W z < 2 ^ W :=
  seedOfSeq_lt c W _

theorem tr_seedOfSeq (c : Nat → Bool) :
    ∀ W τ t, t < W → tr c (seedOfSeq c W τ) t = τ t
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero _)
  | W + 1, τ, t, ht => by
    unfold seedOfSeq
    dsimp only
    split
    · rename_i heq
      by_cases hlt : t < W
      · exact tr_seedOfSeq c W τ t hlt
      · have htW : t = W := by omega
        subst htW
        exact beq_iff_eq.mp heq
    · rename_i hne
      by_cases hlt : t < W
      · rw [tr_flip_lt c (seedOfSeq c W τ) W t hlt]
        exact tr_seedOfSeq c W τ t hlt
      · have htW : t = W := by omega
        subst htW
        rw [tr_flip c (seedOfSeq c t τ) t]
        have hneq : tr c (seedOfSeq c t τ) t ≠ τ t := by
          intro h; exact hne (beq_iff_eq.mpr h)
        cases h1 : tr c (seedOfSeq c t τ) t <;> cases h2 : τ t <;> simp_all

private theorem seedOfSeq_congr (c : Nat → Bool) :
    ∀ W {τ₁ τ₂ : Nat → Bool}, (∀ t, t < W → τ₁ t = τ₂ t) →
      seedOfSeq c W τ₁ = seedOfSeq c W τ₂
  | 0, _, _, _ => rfl
  | W + 1, τ₁, τ₂, h => by
    unfold seedOfSeq
    dsimp only
    rw [seedOfSeq_congr c W (fun t ht => h t (by omega)), h W (by omega)]

theorem traceCode_seedOfTrace (c : Nat → Bool) (W : Nat) (z : List Bool) (hz : z.length = W) :
    traceCode c W (seedOfTrace c W z) = z := by
  apply List.ext_getElem
  · rw [traceCode_length, hz]
  · intro i h1 h2
    have hi : i < W := by rw [traceCode_length] at h1; exact h1
    have hget : (traceCode c W (seedOfTrace c W z))[i] =
        (traceCode c W (seedOfTrace c W z)).getD i false := by
      simp [List.getD_eq_getElem?_getD, h1]
    rw [hget, traceCode_getD c W _ i hi]
    unfold seedOfTrace
    rw [tr_seedOfSeq c W _ i hi]
    simp [List.getD_eq_getElem?_getD, h2]

theorem traceCode_inj (c : Nat → Bool) {W X₁ X₂ : Nat} (h₁ : X₁ < 2 ^ W) (h₂ : X₂ < 2 ^ W)
    (heq : ∀ t, t < W → tr c X₁ t = tr c X₂ t) :
    X₁ = X₂ := by
  have hbits : ∀ j, j < W → X₁.testBit j = X₂.testBit j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      have htr := heq j hj
      cases hb1 : X₁.testBit j <;> cases hb2 : X₂.testBit j
      · rfl
      · exfalso
        have hfl := tr_flip_of_false c (fun i hi => ih i hi (by omega)) hb1 hb2
        rw [htr] at hfl
        cases h0 : tr c X₂ j <;> rw [h0] at hfl <;> exact Bool.noConfusion hfl
      · exfalso
        have hfl := tr_flip_of_false c (fun i hi => (ih i hi (by omega)).symm) hb2 hb1
        rw [← htr] at hfl
        cases h0 : tr c X₁ j <;> rw [h0] at hfl <;> exact Bool.noConfusion hfl
      · rfl
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < W
  · exact hbits j hj
  · have hlt1 : X₁ < 2 ^ j := Nat.lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : X₂ < 2 ^ j := Nat.lt_of_lt_of_le h₂ (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- If `X` matches `τ` for the first `W` ticks, then `seedOfSeq c W τ = X % 2 ^ W`. -/
theorem seedOfSeq_eq_mod (c : Nat → Bool) (W X : Nat) (τ : Nat → Bool)
    (h : ∀ t, t < W → tr c X t = τ t) :
    seedOfSeq c W τ = X % 2 ^ W := by
  apply traceCode_inj c (seedOfSeq_lt c W τ) (Nat.mod_lt X (Nat.two_pow_pos W))
  intro t ht
  rw [tr_seedOfSeq c W τ t ht, tr_mod_eq c W t X ht, h t ht]

theorem seedOfTrace_traceCode_eq_mod (c : Nat → Bool) (W X : Nat) :
    seedOfTrace c W (traceCode c W X) = X % 2 ^ W := by
  unfold seedOfTrace
  apply seedOfSeq_eq_mod
  intro t ht
  exact (traceCode_getD c W X t ht).symm

theorem seedOfTrace_traceCode (c : Nat → Bool) (W X : Nat) (hX : X < 2 ^ W) :
    seedOfTrace c W (traceCode c W X) = X := by
  rw [seedOfTrace_traceCode_eq_mod, Nat.mod_eq_of_lt hX]

/-- Prefix consistency of `seedOfSeq`: truncating `seedOfSeq c (W + Δ) τ` modulo `2 ^ W`
recovers `seedOfSeq c W τ`. -/
theorem seedOfSeq_prefix_consistent (c : Nat → Bool) (W Δ : Nat) (τ : Nat → Bool) :
    seedOfSeq c (W + Δ) τ % 2 ^ W = seedOfSeq c W τ := by
  symm
  apply seedOfSeq_eq_mod
  intro t ht
  exact tr_seedOfSeq c (W + Δ) τ t (by omega)

/-- Prefix consistency of `seedOfTrace`. -/
theorem seedOfTrace_prefix_consistent (c : Nat → Bool) (W Δ : Nat) (z₁ z₂ : List Bool)
    (h1 : z₁.length = W) :
    seedOfTrace c (W + Δ) (z₁ ++ z₂) % 2 ^ W = seedOfTrace c W z₁ := by
  unfold seedOfTrace
  rw [seedOfSeq_prefix_consistent]
  apply seedOfSeq_congr
  intro t ht
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

/-- Exact first-disagreement theorem for `seedOfSeq`: if the first set bit of
`S = seedOfSeq c (W + Δ) τ` at or above position `W` lies at `W + r` (`r < Δ`), then the `W`-bit
prefix seed `seedOfSeq c W τ` reproduces `τ` for all `t < W + r` and disagrees at `t = W + r`. -/
theorem seedOfSeq_first_disagreement (c : Nat → Bool) (W Δ r : Nat) (τ : Nat → Bool)
    (hr : r < Δ)
    (hzero : ∀ j, j < r → (seedOfSeq c (W + Δ) τ).testBit (W + j) = false)
    (hone : (seedOfSeq c (W + Δ) τ).testBit (W + r) = true) :
    (∀ t, t < W + r → tr c (seedOfSeq c W τ) t = τ t) ∧
    tr c (seedOfSeq c W τ) (W + r) = !(τ (W + r)) := by
  let S := seedOfSeq c (W + Δ) τ
  let sW := seedOfSeq c W τ
  have hsW_eq : sW = S % 2 ^ W := (seedOfSeq_prefix_consistent c W Δ τ).symm
  have hbit_agree : ∀ i, i < W + r → sW.testBit i = S.testBit i := by
    intro i hi
    by_cases hiW : i < W
    · rw [hsW_eq, Nat.testBit_mod_two_pow]
      simp [hiW]
    · have hlt : sW < 2 ^ i :=
        Nat.lt_of_lt_of_le (seedOfSeq_lt c W τ) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt]
      have hj := hzero (i - W) (by omega)
      rw [show W + (i - W) = i by omega] at hj
      exact hj.symm
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [tr_congr c (fun i hi => hbit_agree i (by omega))]
    exact tr_seedOfSeq c (W + Δ) τ t (by omega)
  · have hsW_false : sW.testBit (W + r) = false := by
      have hlt : sW < 2 ^ (W + r) :=
        Nat.lt_of_lt_of_le (seedOfSeq_lt c W τ) (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.testBit_lt_two_pow hlt
    have hfl := tr_flip_of_false c hbit_agree hsW_false hone
    rw [tr_seedOfSeq c (W + Δ) τ (W + r) (by omega)] at hfl
    cases h0 : tr c sW (W + r) <;> cases h2 : τ (W + r) <;> rw [h0, h2] at hfl <;>
      first | rfl | exact Bool.noConfusion hfl

/-- Exact first-disagreement theorem for `seedOfTrace`. -/
theorem seedOfTrace_first_disagreement (c : Nat → Bool) (W Δ r : Nat) (z : List Bool)
    (_hz : z.length = W + Δ) (hr : r < Δ)
    (hzero : ∀ j, j < r → (seedOfTrace c (W + Δ) z).testBit (W + j) = false)
    (hone : (seedOfTrace c (W + Δ) z).testBit (W + r) = true) :
    (∀ t, t < W + r → tr c (seedOfTrace c W (z.take W)) t = z.getD t false) ∧
    tr c (seedOfTrace c W (z.take W)) (W + r) = !(z.getD (W + r) false) := by
  have htake : seedOfTrace c W (z.take W) = seedOfSeq c W (fun t => z.getD t false) := by
    unfold seedOfTrace
    apply seedOfSeq_congr
    intro t ht
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left ht]
  rw [htake]
  exact seedOfSeq_first_disagreement c W Δ r (fun t => z.getD t false) hr hzero hone

/-! ### Section 3: Finite-weight left configurations and arbitrary-driver `popcount` escape equivalence -/

private theorem popcount_eq_mod_add_div (n : Nat) :
    popcount n = n % 2 + popcount (n / 2) := by
  by_cases h : n = 0
  · subst h; simp [popcount_zero]
  · exact popcount_step h

private theorem popcount_two_mul_add (q b : Nat) (hb : b < 2) :
    popcount (2 * q + b) = b + popcount q := by
  rw [popcount_eq_mod_add_div]
  have h1 : (2 * q + b) % 2 = b := by omega
  have h2 : (2 * q + b) / 2 = q := by omega
  rw [h1, h2]

private theorem popcount_add_two_pow_of_lt : ∀ (k y : Nat), y < 2 ^ k →
    popcount (2 ^ k + y) = popcount y + 1
  | 0, y, hy => by
    have : y = 0 := by simp at hy; omega
    subst this
    rw [Nat.add_zero, Nat.pow_zero, popcount_eq_mod_add_div 1, popcount_zero]
  | k + 1, y, hy => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq : y / 2 < 2 ^ k := by omega
    have hdecomp1 : 2 ^ (k + 1) + y = 2 * (2 ^ k + y / 2) + y % 2 := by omega
    have hdecomp2 : popcount y = y % 2 + popcount (y / 2) :=
      popcount_eq_mod_add_div y
    rw [hdecomp1, popcount_two_mul_add _ _ (Nat.mod_lt y (by decide)),
      popcount_add_two_pow_of_lt k (y / 2) hq, hdecomp2]
    omega

private theorem popcount_mod_two_pow_le : ∀ (H X : Nat),
    popcount (X % 2 ^ H) ≤ popcount X
  | 0, X => by simp [Nat.mod_one, popcount_zero]
  | H + 1, X => by
    have hpow : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : X / (2 * 2 ^ H) = (X / 2) / 2 ^ H := by
      rw [Nat.div_div_eq_div_mul]
    have h1 := Nat.div_add_mod X (2 * 2 ^ H)
    have h2 := Nat.div_add_mod (X / 2) (2 ^ H)
    have h3 := Nat.div_add_mod X 2
    have hmod : X % 2 ^ (H + 1) = 2 * ((X / 2) % 2 ^ H) + X % 2 := by
      rw [hpow]
      have hmul : 2 * 2 ^ H * (X / (2 * 2 ^ H)) = 2 * (2 ^ H * ((X / 2) / 2 ^ H)) := by
        rw [hdiv, Nat.mul_assoc]
      omega
    rw [hmod, popcount_two_mul_add _ _ (Nat.mod_lt X (by decide)),
      popcount_eq_mod_add_div X]
    have ih := popcount_mod_two_pow_le H (X / 2)
    omega

private theorem popcount_mod_two_pow_succ (X H : Nat) :
    popcount (X % 2 ^ (H + 1)) =
      popcount (X % 2 ^ H) + (if X.testBit H then 1 else 0) := by
  have hmod_eq : X % 2 ^ (H + 1) =
      (if X.testBit H then 2 ^ H else 0) + X % 2 ^ H := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    cases hb : X.testBit H with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.testBit_mod_two_pow]
      by_cases hj : j < H
      · have hj' : j < H + 1 := by omega
        simp [hj, hj']
      · by_cases heq : j = H
        · subst heq; simp [hb]
        · have hj' : ¬ j < H + 1 := by omega
          simp [hj, hj']
    | true =>
      simp only [↓reduceIte]
      by_cases hj : j < H
      · rw [Nat.testBit_two_pow_add_gt hj, Nat.testBit_mod_two_pow]
        have hj' : j < H + 1 := by omega
        simp [hj, hj']
      · by_cases heq : j = H
        · subst heq
          rw [Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow (Nat.mod_lt X (Nat.two_pow_pos _)), hb]
          simp
        · have hj' : ¬ j < H + 1 := by omega
          have hlt : 2 ^ H + X % 2 ^ H < 2 ^ j := by
            have h1 := Nat.mod_lt X (Nat.two_pow_pos H)
            have h2 : 2 ^ (H + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.pow_succ] at h2
            omega
          rw [Nat.testBit_lt_two_pow hlt]
          simp [hj']
  rw [hmod_eq]
  cases X.testBit H with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    exact popcount_add_two_pow_of_lt H (X % 2 ^ H) (Nat.mod_lt X (Nat.two_pow_pos H))

private theorem popcount_eq_filter_range (X : Nat) :
    ∀ H, X < 2 ^ H → popcount X = ((List.range H).filter (fun k => X.testBit k)).length
  | 0, hX => by
    have : X = 0 := by simp at hX; omega
    subst this
    simp [popcount_zero]
  | H + 1, hX => by
    have h1 := popcount_mod_two_pow_succ X H
    rw [Nat.mod_eq_of_lt hX] at h1
    rw [h1, List.range_succ, List.filter_append]
    simp only [List.length_append]
    have hih := popcount_eq_filter_range (X % 2 ^ H) H (Nat.mod_lt X (Nat.two_pow_pos H))
    rw [hih]
    have hflt : (List.range H).filter (fun k => (X % 2 ^ H).testBit k) =
        (List.range H).filter (fun k => X.testBit k) := by
      apply List.filter_congr
      intro k hk
      rw [List.mem_range] at hk
      rw [Nat.testBit_mod_two_pow]
      simp [hk]
    rw [hflt]
    cases hb : X.testBit H <;> simp [hb]

/-- A left-half configuration `s : Int → Bool` has at most `B` black cells on `p < 0`. -/
def HasAtMostBlack (B : Nat) (s : Int → Bool) : Prop :=
  ∃ pts : List Nat, pts.Nodup ∧ pts.length ≤ B ∧
    ∀ k : Nat, s (-1 - (k : Int)) = true → k ∈ pts

private theorem foldl_max_ge : ∀ (l : List Nat) (acc : Nat),
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc
  | [], acc => ⟨Nat.le_refl acc, fun _ hx => by simp at hx⟩
  | a :: as, acc => by
    have ih := foldl_max_ge as (max acc a)
    refine ⟨Nat.le_trans (Nat.le_max_left acc a) ih.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans (Nat.le_max_right acc x) ih.1
    · exact ih.2 x hx'

/-- Every left-half configuration with `HasAtMostBlack B s` is finitely supported. -/
theorem finSupp_of_hasAtMostBlack {B : Nat} {s : Int → Bool} (h : HasAtMostBlack B s) :
    ∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false := by
  obtain ⟨pts, _, _, hpts⟩ := h
  refine ⟨pts.foldl max 0 + 1, fun p hp => ?_⟩
  cases hs : s p with
  | false => rfl
  | true =>
    exfalso
    have hk : (-1 - p).toNat ∈ pts := by
      apply hpts
      rwa [show -1 - ((-1 - p).toNat : Int) = p by omega]
    have hle := (foldl_max_ge pts 0).2 _ hk
    omega

private theorem nodup_length_le_of_subset :
    ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset as (l₂.erase a) hnd' hsub'
    have hlen := List.length_erase_of_mem ha
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- Any `M`-cell `enc` packing of a left-half configuration with `HasAtMostBlack B s` has binary
Hamming weight at most `B`. -/
theorem popcount_enc_le {B : Nat} {s : Int → Bool} (h : HasAtMostBlack B s) (M : Nat) :
    popcount (enc (fun i => s (-1 - (i : Int))) M) ≤ B := by
  obtain ⟨pts, _, hlen, hpts⟩ := h
  let X := enc (fun i => s (-1 - (i : Int))) M
  rw [popcount_eq_filter_range X M (enc_lt _ M)]
  have hnd : ((List.range M).filter (fun k => X.testBit k)).Nodup :=
    List.nodup_range.filter _
  have hsub : ∀ k ∈ (List.range M).filter (fun k => X.testBit k), k ∈ pts := by
    intro k hk
    simp only [List.mem_filter, List.mem_range, X, testBit_enc] at hk
    have htb : s (-1 - (k : Int)) = true := by simpa [hk.1] using hk.2
    exact hpts k htb
  exact Nat.le_trans (nodup_length_le_of_subset _ pts hnd hsub) hlen

private theorem nondecreasing_bounded_stabilizes (w : Nat → Nat) :
    ∀ B, (∀ n, w n ≤ w (n + 1)) → (∀ n, w n ≤ B) → ∃ N, ∀ n, N ≤ n → w n = w N
  | 0, _, hbnd => ⟨0, fun n _ => by have h1 := hbnd n; have h2 := hbnd 0; omega⟩
  | B + 1, hmono, hbnd => by
    by_cases hle : ∀ n, w n ≤ B
    · exact nondecreasing_bounded_stabilizes w B hmono hle
    · have hex : ∃ N, ¬ w N ≤ B := Classical.not_forall.mp hle
      obtain ⟨N, hN⟩ := hex
      have hNeq : w N = B + 1 := by have := hbnd N; omega
      refine ⟨N, fun n hn => ?_⟩
      have hge : ∀ d, w N ≤ w (N + d) := by
        intro d
        induction d with
        | zero => exact Nat.le_refl _
        | succ d ih => exact Nat.le_trans ih (hmono (N + d))
      have hge_n : w N ≤ w n := by
        have := hge (n - N)
        rwa [show N + (n - N) = n by omega] at this
      have htop := hbnd n
      omega

private theorem seedOfSeq_popcount_step (c : Nat → Bool) (τ : Nat → Bool) (H : Nat) :
    (seedOfSeq c (H + 1) τ = seedOfSeq c H τ ∧
      popcount (seedOfSeq c (H + 1) τ) = popcount (seedOfSeq c H τ)) ∨
    (seedOfSeq c (H + 1) τ = 2 ^ H + seedOfSeq c H τ ∧
      popcount (seedOfSeq c (H + 1) τ) = popcount (seedOfSeq c H τ) + 1) := by
  have hdef : seedOfSeq c (H + 1) τ =
      if tr c (seedOfSeq c H τ) H == τ H then
        seedOfSeq c H τ
      else
        2 ^ H + seedOfSeq c H τ := rfl
  rw [hdef]
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, popcount_add_two_pow_of_lt H (seedOfSeq c H τ) (seedOfSeq_lt c H τ)⟩

/-- Pointwise bounded-weight stabilization: an infinite column-`-1` sequence `τ` is realized by
some finite seed `X : Nat` of Hamming weight `≤ B` iff every finite prefix seed
`seedOfSeq c H τ` has Hamming weight `≤ B`. -/
theorem exists_seed_popcount_le_iff (c : Nat → Bool) (τ : Nat → Bool) (B : Nat) :
    (∃ X : Nat, popcount X ≤ B ∧ ∀ t, tr c X t = τ t) ↔
    (∀ H : Nat, popcount (seedOfSeq c H τ) ≤ B) := by
  constructor
  · rintro ⟨X, hB, hX⟩ H
    rw [seedOfSeq_eq_mod c H X τ (fun t _ => hX t)]
    exact Nat.le_trans (popcount_mod_two_pow_le H X) hB
  · intro hbnd
    have hmono : ∀ H, popcount (seedOfSeq c H τ) ≤ popcount (seedOfSeq c (H + 1) τ) := by
      intro H
      rcases seedOfSeq_popcount_step c τ H with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
    obtain ⟨N, hN⟩ := nondecreasing_bounded_stabilizes
      (fun H => popcount (seedOfSeq c H τ)) B hmono hbnd
    have hconst : ∀ d, seedOfSeq c (N + d) τ = seedOfSeq c N τ := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        have heq := hN (N + d + 1) (by omega)
        have heq0 := hN (N + d) (by omega)
        rcases seedOfSeq_popcount_step c τ (N + d) with ⟨hs, _⟩ | ⟨_, hinc⟩
        · rw [show N + (d + 1) = N + d + 1 by omega, hs, ih]
        · omega
    refine ⟨seedOfSeq c N τ, hbnd N, fun t => ?_⟩
    rw [← hconst (t + 1)]
    exact tr_seedOfSeq c (N + (t + 1)) τ t (by omega)

section WeightEscapeKoenig

variable (c : Nat → Bool) (P : List Bool → Bool) (B : Nat)

private def InWtTree (z : List Bool) : Prop :=
  P z = true ∧ popcount (seedOfTrace c z.length z) ≤ B

private def InfExt (u : List Bool) : Prop :=
  ∀ d : Nat, ∃ v : List Bool, v.length = d ∧ InWtTree c P B (u ++ v)

private theorem inWtTree_prefix (hP : ∀ z b, P (z ++ [b]) = true → P z = true)
    {z : List Bool} {b : Bool} (h : InWtTree c P B (z ++ [b])) :
    InWtTree c P B z := by
  refine ⟨hP z b h.1, ?_⟩
  have hlen : (z ++ [b]).length = z.length + 1 := by simp
  have hpref := seedOfTrace_prefix_consistent c z.length 1 z [b] rfl
  rw [← hpref]
  have hle := popcount_mod_two_pow_le z.length (seedOfTrace c (z.length + 1) (z ++ [b]))
  have h2 : popcount (seedOfTrace c (z.length + 1) (z ++ [b])) ≤ B := by
    have := h.2
    rwa [hlen] at this
  exact Nat.le_trans hle h2

private theorem inWtTree_append_prefix_len (hP : ∀ z b, P (z ++ [b]) = true → P z = true) :
    ∀ (n : Nat) (u v : List Bool), v.length = n → InWtTree c P B (u ++ v) → InWtTree c P B u
  | 0, u, v, hv, h => by
    have : v = [] := List.eq_nil_of_length_eq_zero hv
    subst this
    simpa using h
  | n + 1, u, v, hv, h => by
    have hsplit : v.take n ++ [v.getD n false] = v := by
      apply List.ext_getElem
      · simp [hv]
      · intro i h1 h2
        by_cases hi : i < n
        · rw [List.getElem_append_left (by simp [hv]; omega), List.getElem_take]
        · have hin : i = n := by omega
          subst hin
          rw [List.getElem_append_right (by simp [hv])]
          simp [List.getD_eq_getElem?_getD, hv]
    rw [← hsplit, ← List.append_assoc] at h
    exact inWtTree_append_prefix_len hP n u (v.take n) (by simp [hv])
      (inWtTree_prefix c P B hP h)

private theorem inWtTree_append_prefix (hP : ∀ z b, P (z ++ [b]) = true → P z = true)
    (u v : List Bool) : InWtTree c P B (u ++ v) → InWtTree c P B u :=
  inWtTree_append_prefix_len c P B hP v.length u v rfl

private theorem infExt_step (hP : ∀ z b, P (z ++ [b]) = true → P z = true)
    (u : List Bool) (hu : InfExt c P B u) :
    InfExt c P B (u ++ [false]) ∨ InfExt c P B (u ++ [true]) := by
  apply Classical.byContradiction
  intro hneg
  have h0 : ¬ InfExt c P B (u ++ [false]) := fun h => hneg (Or.inl h)
  have h1 : ¬ InfExt c P B (u ++ [true]) := fun h => hneg (Or.inr h)
  obtain ⟨d0, hd0⟩ := Classical.not_forall.mp h0
  obtain ⟨d1, hd1⟩ := Classical.not_forall.mp h1
  obtain ⟨v, hvlen, hvin⟩ := hu (max d0 d1 + 1)
  cases v with
  | nil => simp at hvlen
  | cons b bs =>
    have hblen : bs.length = max d0 d1 := by simp at hvlen; omega
    have hassoc : u ++ (b :: bs) = (u ++ [b]) ++ bs := by simp
    rw [hassoc] at hvin
    cases b with
    | false =>
      have htake : bs.take d0 ++ bs.drop d0 = bs := List.take_append_drop d0 bs
      rw [← htake, ← List.append_assoc] at hvin
      exact hd0 ⟨bs.take d0, by simp; omega,
        inWtTree_append_prefix c P B hP _ _ hvin⟩
    | true =>
      have htake : bs.take d1 ++ bs.drop d1 = bs := List.take_append_drop d1 bs
      rw [← htake, ← List.append_assoc] at hvin
      exact hd1 ⟨bs.take d1, by simp; omega,
        inWtTree_append_prefix c P B hP _ _ hvin⟩

open Classical in
private noncomputable def wtStep (u : List Bool) : Bool :=
  if InfExt c P B (u ++ [false]) then false else true

private noncomputable def wtBranch : Nat → List Bool
  | 0 => []
  | n + 1 => wtBranch n ++ [wtStep c P B (wtBranch n)]

private theorem wtBranch_length : ∀ n, (wtBranch c P B n).length = n
  | 0 => rfl
  | n + 1 => by simp [wtBranch, wtBranch_length n]

private theorem wtBranch_infExt (hP : ∀ z b, P (z ++ [b]) = true → P z = true)
    (h0 : InfExt c P B []) : ∀ n, InfExt c P B (wtBranch c P B n)
  | 0 => h0
  | n + 1 => by
    have ih := wtBranch_infExt hP h0 n
    unfold wtBranch wtStep
    by_cases h : InfExt c P B (wtBranch c P B n ++ [false])
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact (infExt_step c P B hP _ ih).resolve_left h

private theorem wtBranch_getD_stable (i : Nat) :
    ∀ n, i < n → (wtBranch c P B n).getD i false = (wtBranch c P B (i + 1)).getD i false
  | 0, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hi => by
    by_cases hin : i = n
    · subst hin; rfl
    · unfold wtBranch
      simp only [List.getD_eq_getElem?_getD]
      have hlen : i < (wtBranch c P B n).length := by rw [wtBranch_length]; omega
      rw [List.getElem?_append_left hlen]
      exact wtBranch_getD_stable i n (by omega)

private theorem wtBranch_eq_map (n : Nat) :
    wtBranch c P B n = (List.range n).map (fun i => (wtBranch c P B (i + 1)).getD i false) := by
  apply List.ext_getElem
  · simp [wtBranch_length]
  · intro i h1 h2
    have hi : i < n := by rw [wtBranch_length] at h1; exact h1
    have hget : (wtBranch c P B n)[i] = (wtBranch c P B n).getD i false := by
      simp [List.getD_eq_getElem?_getD, h1]
    rw [hget, wtBranch_getD_stable c P B i n hi]
    simp

end WeightEscapeKoenig

/-- Fixed-support weight-escape equivalence: for any driver `c` and prefix-closed trace predicate
`P : List Bool → Bool`, no finite seed `X : Nat` satisfies `P` at all horizons iff every
Hamming-weight budget `B : Nat` is eventually exceeded by all `P`-accepted traces. -/
theorem no_finite_seed_iff_weight_escape (c : Nat → Bool) (P : List Bool → Bool)
    (hP : ∀ z b, P (z ++ [b]) = true → P z = true) :
    (∀ X : Nat, ∃ H, P (traceCode c H X) = false) ↔
    (∀ B : Nat, ∃ H, ∀ z : List Bool, z.length = H → P z = true →
      B < popcount (seedOfTrace c H z)) := by
  constructor
  · intro hno B
    apply Classical.byContradiction
    intro hneg
    have h0 : InfExt c P B [] := by
      intro d
      have hnd := Classical.not_forall.mp (not_exists.mp hneg d)
      obtain ⟨z, hz⟩ := hnd
      have hzlen : z.length = d := Classical.byContradiction fun h => hz (fun h' => absurd h' h)
      have hrest : ¬ (P z = true → B < popcount (seedOfTrace c d z)) :=
        fun h => hz (fun _ => h)
      have hzP : P z = true := Classical.byContradiction fun h => hrest (fun h' => absurd h' h)
      have hwt : popcount (seedOfTrace c d z) ≤ B := by
        have hlt : ¬ B < popcount (seedOfTrace c d z) := fun h => hrest (fun _ => h)
        omega
      refine ⟨z, hzlen, hzP, ?_⟩
      simpa [hzlen] using hwt
    let τ : Nat → Bool := fun i => (wtBranch c P B (i + 1)).getD i false
    have hbr : ∀ H, InWtTree c P B (wtBranch c P B H) := by
      intro H
      obtain ⟨v, hvlen, hvin⟩ := wtBranch_infExt c P B hP h0 H 0
      have hv : v = [] := List.eq_nil_of_length_eq_zero hvlen
      subst hv
      simpa using hvin
    have hwt_all : ∀ H, popcount (seedOfSeq c H τ) ≤ B := by
      intro H
      have h1 := (hbr H).2
      rw [wtBranch_length] at h1
      have hcongr : seedOfSeq c H τ = seedOfTrace c H (wtBranch c P B H) := by
        unfold seedOfTrace
        apply seedOfSeq_congr
        intro t ht
        exact (wtBranch_getD_stable c P B t H ht).symm
      rw [hcongr]
      exact h1
    obtain ⟨X, _, hX⟩ := (exists_seed_popcount_le_iff c τ B).mpr hwt_all
    obtain ⟨H, hH⟩ := hno X
    have htr : traceCode c H X = wtBranch c P B H := by
      rw [wtBranch_eq_map]
      apply List.map_congr_left
      intro t _
      exact hX t
    rw [htr, (hbr H).1] at hH
    exact Bool.noConfusion hH
  · intro hesc X
    obtain ⟨H, hH⟩ := hesc (popcount X)
    cases hPval : P (traceCode c H X) with
    | false => exact ⟨H, hPval⟩
    | true =>
      exfalso
      have hgt := hH (traceCode c H X) (traceCode_length c H X) hPval
      rw [seedOfTrace_traceCode_eq_mod] at hgt
      have hle := popcount_mod_two_pow_le H X
      omega

end Rule30DrivenLeftWeightEscape
end Ruliology.CellularAutomata
