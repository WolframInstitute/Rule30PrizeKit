module

public import Ruliology.CellularAutomata.Rule30Certificates.TwoColumnEntropyEight
public import Ruliology.CellularAutomata.Rule30TwoColumnEntropy

/-!
# Rule 30 two-column word growth: `O((5235 / 2321) ^ n)` via a 32,615-state strip eigenvector

Every realizable length-`(m + 1)` two-column word `(evol x t a, evol x t (a + 1))` (`0 ≤ t ≤ m`,
`x : Int → Bool`) is reconstructed from the shifted center trace `b_t = evol x t (a + 1)` (`t < m`),
the compatible OR trace `o_t = evol x t (a + 1) || evol x t (a + 2)` (`t < m`), and the two final
bits `(evol x m a, evol x m (a + 1))`, reusing `Rule30TwoColumnEntropy.decodeTwoCol`.

Using the minimized 32,615-state width-8 eastern-strip subset automaton and 24-bit integer
super-eigenvector in `Rule30Certificates.TwoColumnEntropyEight`, this module proves:
* `twoColCount_succ_le_eight`: `2321 ^ m * twoColCount a (m + 1) ≤ 97 * 5235 ^ m`
* `twoColCount_le_eight`: `twoColCount a n ≤ 43 * 5235 ^ n / 2321 ^ n`
* `twoColCount_le_203_90`: `twoColCount a n ≤ 43 * 203 ^ n / 90 ^ n`
* `rate_eight_lt_seven`: `5235 * 65 < 148 * 2321` (strictly sharper than `Rule30TwoColumnEntropy`)
* `rate_lt_20_17`: `5235 ^ 17 < 2 ^ 20 * 2321 ^ 17` (`log₂(5235/2321) < 20/17`)
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoColumnEntropyEight

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30LeftRichnessStripCert
open Rule30TwoColumnEntropy Rule30Certificates.StripButterfly Rule30Certificates.TwoColumnEntropyEight

/-! ### Width-8 Strip Soundness -/

private theorem wWf8_eq (q : Nat) : wWf8 q = if q < kM8 then wRaw8 q else 0 := by
  unfold wWf8
  cases h : Nat.ble (Nat.add q 1) kM8 <;> dsimp only
  · have hge : ¬ q < kM8 := by
      intro hlt
      have hb : Nat.ble (Nat.add q 1) kM8 = true := Nat.ble_eq_true_of_le (by rw [Nat.add_eq]; omega)
      rw [h] at hb; cases hb
    simp [hge]
  · have hlt : q < kM8 := by
      have hle := Nat.le_of_ble_eq_true h
      rw [Nat.add_eq] at hle
      omega
    simp [hlt]

private theorem chkEdge8_spec {sm q' s' : Nat} (h : chkEdge8 sm q' = true)
    (hs' : s' < 128) (hbit : sm.testBit s' = true) :
    q' < kM8 ∧ (maskOf8 q').testBit s' = true := by
  unfold chkEdge8 at h
  cases hble : Nat.ble (Nat.add q' 1) kM8 <;> rw [hble] at h <;> dsimp only at h
  · have hzero : sm = 0 := Nat.eq_of_beq_eq_true h
    subst hzero; simp at hbit
  · have hlt : q' < kM8 := by
      have hle := Nat.le_of_ble_eq_true hble
      rw [Nat.add_eq] at hle
      omega
    have hland : Nat.land sm (Nat.xor all128 (maskOf8 q')) = 0 := Nat.eq_of_beq_eq_true h
    have hb := congrArg (fun z => z.testBit s') hland
    simp only [testBit_land', Nat.zero_testBit, testBit_xor'] at hb
    have hall : all128.testBit s' = true := by
      rw [show all128 = 2 ^ 128 - 1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hs'
    rw [hbit, hall] at hb
    refine ⟨hlt, ?_⟩
    cases hm_bit : (maskOf8 q').testBit s' <;> rw [hm_bit] at hb <;> revert hb <;> decide

private theorem cert8_facts :
    maskOf8 0 = all128 ∧ wWf8 0 = w0_8 ∧
    ∀ q, q < kM8 →
      wMin8 ≤ wWf8 q ∧
      eigQ8 * (wWf8 (e00_8 q) + wWf8 (e01_8 q) + wWf8 (e11_8 q)) ≤ eigP8 * wWf8 q ∧
      chkEdge8 (step00 (maskOf8 q)) (e00_8 q) = true ∧
      chkEdge8 (step01 (maskOf8 q)) (e01_8 q) = true ∧
      chkEdge8 (step11 (maskOf8 q)) (e11_8 q) = true := by
  obtain ⟨hm0, hw0⟩ := (Bool.and_eq_true _ _).mp init8_ok
  refine ⟨Nat.eq_of_beq_eq_true hm0, ?_, fun q hq => ?_⟩
  · rw [wWf8_eq 0, ite_eq_left (by decide : 0 < kM8)]
    exact Nat.eq_of_beq_eq_true hw0
  · have hlt15 : q < 2 ^ 15 := Nat.lt_trans hq (by decide : kM8 < 2 ^ 15)
    have hc := allPow2_spec chkNode8 15 0 q hlt15 cert8_ok
    rw [Nat.zero_add] at hc
    unfold chkNode8 at hc
    have hb : Nat.ble (Nat.add q 1) kM8 = true := Nat.ble_eq_true_of_le (by rw [Nat.add_eq]; omega)
    rw [hb] at hc; dsimp only at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨hwmin, hstep⟩, _⟩, ⟨hc0, hc1⟩, hc2⟩
    rw [wWf8_eq q, ite_eq_left hq]
    exact ⟨Nat.le_of_ble_eq_true hwmin, Nat.le_of_ble_eq_true hstep, hc0, hc1, hc2⟩

/-! ### Minimized Width-8 Strip Language and Weight Bound -/

/-- OR-trace words accepted from minimized width-8 strip state `q` along center trace `b`. -/
noncomputable def dfaWords8 : Nat → List Bool → List (List Bool)
  | q, [] => if q < kM8 then [[]] else []
  | q, false :: cs =>
    if q < kM8 then
      (dfaWords8 (e00_8 q) cs).map (false :: ·) ++ (dfaWords8 (e01_8 q) cs).map (true :: ·)
    else []
  | q, true :: cs =>
    if q < kM8 then (dfaWords8 (e11_8 q) cs).map (true :: ·) else []

private theorem strip7_or_words_mem_aux (x : Int → Bool) : ∀ n t q, q < kM8 →
    (maskOf8 q).testBit (rStrip7 x t) = true →
    segment (fun i => evol x i 0 || evol x i 1) t n ∈
      dfaWords8 q (segment (fun i => evol x i 0) t n)
  | 0, _, q, hq, _ => by simp [segment, dfaWords8, hq]
  | n + 1, t, q, hq, hm => by
    obtain ⟨_, _, hfacts⟩ := cert8_facts
    obtain ⟨_, _, hc0, hc1, hc2⟩ := hfacts q hq
    have hs_lt : rStrip7 x t < 128 := code7_lt _
    have hs0 : (rStrip7 x t).testBit 0 = evol x t 1 := code7_testBit _ 0 (by decide)
    have hs'_lt : rStrip7 x (t + 1) < 128 := code7_lt _
    simp only [segment]
    cases hc_val : evol x t 0
    · simp only [dfaWords8, hq, ↓reduceIte, Bool.false_or]
      cases h1_val : evol x t 1
      · have hsm := step00_sound hs_lt hm (by rw [hs0, h1_val]) (evol x t 8)
        have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc; rw [← hsucc] at hsm
        obtain ⟨hq', hm'⟩ := chkEdge8_spec hc0 hs'_lt hsm
        exact List.mem_append_left _
          (List.mem_map.mpr ⟨_, strip7_or_words_mem_aux x n (t + 1) (e00_8 q) hq' hm', rfl⟩)
      · have hsm := step01_sound hs_lt hm (by rw [hs0, h1_val]) (evol x t 8)
        have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc; rw [← hsucc] at hsm
        obtain ⟨hq', hm'⟩ := chkEdge8_spec hc1 hs'_lt hsm
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨_, strip7_or_words_mem_aux x n (t + 1) (e01_8 q) hq' hm', rfl⟩)
    · simp only [dfaWords8, hq, ↓reduceIte, Bool.true_or]
      have hsm := step11_sound hs_lt hm (evol x t 8)
      have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc; rw [← hsucc] at hsm
      obtain ⟨hq', hm'⟩ := chkEdge8_spec hc2 hs'_lt hsm
      exact List.mem_map.mpr ⟨_, strip7_or_words_mem_aux x n (t + 1) (e11_8 q) hq' hm', rfl⟩

/-- Every length-`n` OR trace `evol x · 0 || evol x · 1` is accepted by the minimized width-8
strip automaton from start state `0` on the matching center trace `evol x · 0`. -/
theorem strip7_or_words_mem (x : Int → Bool) (t n : Nat) :
    segment (fun i => evol x i 0 || evol x i 1) t n ∈
      dfaWords8 0 (segment (fun i => evol x i 0) t n) := by
  obtain ⟨hm0, _, _⟩ := cert8_facts
  apply strip7_or_words_mem_aux x n t 0 (by decide)
  rw [hm0, show all128 = 2 ^ 128 - 1 by decide, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (code7_lt _)

private noncomputable def dfaPairList8 : Nat → Nat → List (List Bool × List Bool)
  | q, 0 => if q < kM8 then [([], [])] else []
  | q, m + 1 =>
    if q < kM8 then
      ((dfaPairList8 (e00_8 q) m).map (fun p => (false :: p.1, false :: p.2)) ++
       (dfaPairList8 (e01_8 q) m).map (fun p => (false :: p.1, true :: p.2))) ++
      (dfaPairList8 (e11_8 q) m).map (fun p => (true :: p.1, true :: p.2))
    else []

private theorem mem_dfaPairList8 : ∀ (b : List Bool) (q : Nat) (o : List Bool),
    o ∈ dfaWords8 q b → (b, o) ∈ dfaPairList8 q b.length
  | [], q, o, ho => by
    by_cases hq : q < kM8
    · simp only [dfaWords8, hq, ↓reduceIte, List.mem_singleton] at ho
      subst ho; simp [dfaPairList8, hq]
    · simp [dfaWords8, hq] at ho
  | false :: cs, q, o, ho => by
    by_cases hq : q < kM8
    · simp only [dfaWords8, hq, ↓reduceIte, List.mem_append, List.mem_map] at ho
      simp only [List.length_cons, dfaPairList8, hq, ↓reduceIte]
      rcases ho with ⟨os, hos, rfl⟩ | ⟨os, hos, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList8 cs (e00_8 q) os hos, rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList8 cs (e01_8 q) os hos, rfl⟩))
    · simp [dfaWords8, hq] at ho
  | true :: cs, q, o, ho => by
    by_cases hq : q < kM8
    · simp only [dfaWords8, hq, ↓reduceIte, List.mem_map] at ho
      obtain ⟨os, hos, rfl⟩ := ho
      simp only [List.length_cons, dfaPairList8, hq, ↓reduceIte]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList8 cs (e11_8 q) os hos, rfl⟩)
    · simp [dfaWords8, hq] at ho

private theorem dfaPairList8_weight_bound : ∀ (m q : Nat),
    eigQ8 ^ m * wMin8 * (dfaPairList8 q m).length ≤ eigP8 ^ m * wWf8 q
  | 0, q => by
    obtain ⟨_, _, hfacts⟩ := cert8_facts
    by_cases hq : q < kM8
    · have hmin := (hfacts q hq).1
      simp only [dfaPairList8, hq, ↓reduceIte, List.length_singleton,
        Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      exact hmin
    · simp [dfaPairList8, hq]
  | m + 1, q => by
    obtain ⟨_, _, hfacts⟩ := cert8_facts
    by_cases hq : q < kM8
    · obtain ⟨_, hstep, _⟩ := hfacts q hq
      have ih0 := dfaPairList8_weight_bound m (e00_8 q)
      have ih1 := dfaPairList8_weight_bound m (e01_8 q)
      have ih2 := dfaPairList8_weight_bound m (e11_8 q)
      simp only [dfaPairList8, hq, ↓reduceIte, List.length_append, List.length_map]
      let L0 := (dfaPairList8 (e00_8 q) m).length
      let L1 := (dfaPairList8 (e01_8 q) m).length
      let L2 := (dfaPairList8 (e11_8 q) m).length
      change eigQ8 ^ (m + 1) * wMin8 * (L0 + L1 + L2) ≤ eigP8 ^ (m + 1) * wWf8 q
      calc eigQ8 ^ (m + 1) * wMin8 * (L0 + L1 + L2)
          = eigQ8 * (eigQ8 ^ m * wMin8 * L0 + eigQ8 ^ m * wMin8 * L1 + eigQ8 ^ m * wMin8 * L2) := by
              rw [Nat.pow_succ]; simp only [Nat.mul_add]; ac_rfl
        _ ≤ eigQ8 * (eigP8 ^ m * wWf8 (e00_8 q) + eigP8 ^ m * wWf8 (e01_8 q) +
              eigP8 ^ m * wWf8 (e11_8 q)) :=
              Nat.mul_le_mul_left eigQ8 (Nat.add_le_add (Nat.add_le_add ih0 ih1) ih2)
        _ = eigP8 ^ m * (eigQ8 * (wWf8 (e00_8 q) + wWf8 (e01_8 q) + wWf8 (e11_8 q))) := by
              simp only [Nat.mul_add]; ac_rfl
        _ ≤ eigP8 ^ m * (eigP8 * wWf8 q) := Nat.mul_le_mul_left _ hstep
        _ = eigP8 ^ (m + 1) * wWf8 q := by rw [Nat.pow_succ]; ac_rfl
    · simp [dfaPairList8, hq]

private noncomputable def twoColCover8 (m : Nat) : List (List (Bool × Bool)) :=
  let ps := dfaPairList8 0 m
  ((ps.map fun p => decodeTwoCol false false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol false true p.1 p.2)) ++
  ((ps.map fun p => decodeTwoCol true false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol true true p.1 p.2))

private theorem twoColWord_mem_cover8 (a : Int) (m : Nat) (x : Int → Bool) :
    twoColWord a (m + 1) x ∈ twoColCover8 m := by
  let y : Int → Bool := fun q => x (q + (a + 1))
  let b := segment (fun i => evol y i 0) 0 m
  let o := segment (fun i => evol y i 0 || evol y i 1) 0 m
  have hmem : o ∈ dfaWords8 0 b := strip7_or_words_mem y 0 m
  have hblen : b.length = m := segment_length _ 0 m
  have hp : (b, o) ∈ dfaPairList8 0 m := by
    rw [← hblen]
    exact mem_dfaPairList8 b 0 o hmem
  have hrec : twoColWord a (m + 1) x = decodeTwoCol (evol y m (-1)) (evol y m 0) b o := by
    rw [twoColWord_eq_segNeg1]
    simpa [y, b, o] using (decodeTwoCol_evol y m 0).symm
  rw [hrec]
  unfold twoColCover8
  cases evol y m (-1) <;> cases evol y m 0
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))

private theorem twoColCover8_length (m : Nat) :
    (twoColCover8 m).length = 4 * (dfaPairList8 0 m).length := by
  unfold twoColCover8
  simp only [List.length_append, List.length_map]
  omega

/-! ### Headline Bounds -/

/-- Raw scaled upper bound from the width-8 super-eigenvector at length `m + 1`. -/
theorem twoColCount_scaled_succ_eight (a : Int) (m : Nat) :
    694114 * 2321 ^ m * twoColCount a (m + 1) ≤ 4 * 16776192 * 5235 ^ m := by
  have hcov : twoColCount a (m + 1) ≤ 4 * (dfaPairList8 0 m).length := by
    rw [← twoColCover8_length m]
    exact twoColCount_le_cover (twoColWord_mem_cover8 a m)
  have hw := dfaPairList8_weight_bound m 0
  rw [cert8_facts.2.1] at hw
  dsimp only [eigQ8, eigP8, wMin8, w0_8] at hw
  calc 694114 * 2321 ^ m * twoColCount a (m + 1)
      ≤ 694114 * 2321 ^ m * (4 * (dfaPairList8 0 m).length) := Nat.mul_le_mul_left _ hcov
    _ = 4 * (2321 ^ m * 694114 * (dfaPairList8 0 m).length) := by ac_rfl
    _ ≤ 4 * (5235 ^ m * 16776192) := Nat.mul_le_mul_left 4 hw
    _ = 4 * 16776192 * 5235 ^ m := by ac_rfl

/-- Cleared-denominator upper bound on length-`(m + 1)` two-column words. -/
theorem twoColCount_succ_le_eight (a : Int) (m : Nat) :
    2321 ^ m * twoColCount a (m + 1) ≤ 97 * 5235 ^ m := by
  have h := twoColCount_scaled_succ_eight a m
  have hc : 4 * 16776192 * 5235 ^ m ≤ 694114 * (97 * 5235 ^ m) := by
    rw [← Nat.mul_assoc 694114 97]
    exact Nat.mul_le_mul_right (5235 ^ m) (by decide : 4 * 16776192 ≤ 694114 * 97)
  have h' : 694114 * (2321 ^ m * twoColCount a (m + 1)) ≤ 694114 * (97 * 5235 ^ m) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans h hc
  exact Nat.le_of_mul_le_mul_left h' (by decide : 0 < 694114)

/-- Cleared-denominator upper bound on length-`n` two-column words for all `n`. -/
theorem twoColCount_mul_le_eight (a : Int) : ∀ n : Nat,
    2321 ^ n * twoColCount a n ≤ 43 * 5235 ^ n
  | 0 => by rw [twoColCount_zero]; decide
  | m + 1 => by
    have h := twoColCount_scaled_succ_eight a m
    have hc : 2321 * (4 * 16776192 * 5235 ^ m) ≤ 694114 * (43 * 5235 ^ (m + 1)) := by
      rw [Nat.pow_succ]
      calc 2321 * (4 * 16776192 * 5235 ^ m)
          = (2321 * 4 * 16776192) * 5235 ^ m := by ac_rfl
        _ ≤ (694114 * 43 * 5235) * 5235 ^ m :=
            Nat.mul_le_mul_right (5235 ^ m) (by decide : 2321 * 4 * 16776192 ≤ 694114 * 43 * 5235)
        _ = 694114 * (43 * (5235 ^ m * 5235)) := by ac_rfl
    have h' : 694114 * (2321 ^ (m + 1) * twoColCount a (m + 1)) ≤
        694114 * (43 * 5235 ^ (m + 1)) := calc
      694114 * (2321 ^ (m + 1) * twoColCount a (m + 1))
          = 2321 * (694114 * 2321 ^ m * twoColCount a (m + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 2321 * (4 * 16776192 * 5235 ^ m) := Nat.mul_le_mul_left 2321 h
        _ ≤ 694114 * (43 * 5235 ^ (m + 1)) := hc
    exact Nat.le_of_mul_le_mul_left h' (by decide : 0 < 694114)

/-- Upper bound `twoColCount a n ≤ 43 * 5235 ^ n / 2321 ^ n` for all `a` and `n`. -/
theorem twoColCount_le_eight (a : Int) (n : Nat) :
    twoColCount a n ≤ 43 * 5235 ^ n / 2321 ^ n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2321))).mpr
  rw [Nat.mul_comm]
  exact twoColCount_mul_le_eight a n

/-- Any list of configurations with pairwise distinct length-`n` two-column words has length at
most `43 * 5235 ^ n / 2321 ^ n`. -/
theorem nodup_twoColWords_le_eight (a : Int) (n : Nat) (xs : List (Int → Bool))
    (hnd : (xs.map (twoColWord a n)).Nodup) :
    xs.length ≤ 43 * 5235 ^ n / 2321 ^ n := by
  have hsub : xs.map (twoColWord a n) ⊆ twoColLanguage a n := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact mem_twoColLanguage.mpr ⟨x, rfl⟩
  have hlen : xs.length ≤ twoColCount a n := by
    simpa [twoColCount] using hnd.length_le_of_subset hsub
  exact Nat.le_trans hlen (twoColCount_le_eight a n)

/-- Compact rational-base corollary `twoColCount a n ≤ 43 * 203 ^ n / 90 ^ n`. -/
theorem twoColCount_le_203_90 (a : Int) (n : Nat) :
    twoColCount a n ≤ 43 * 203 ^ n / 90 ^ n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 90))).mpr
  have hfrac : 5235 * 90 ≤ 203 * 2321 := by decide
  have hpow : 5235 ^ n * 90 ^ n ≤ 203 ^ n * 2321 ^ n := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hfrac n
  have hmul := twoColCount_mul_le_eight a n
  have hscaled : 2321 ^ n * (twoColCount a n * 90 ^ n) ≤ 2321 ^ n * (43 * 203 ^ n) := calc
    2321 ^ n * (twoColCount a n * 90 ^ n)
        = (2321 ^ n * twoColCount a n) * 90 ^ n := by ac_rfl
      _ ≤ (43 * 5235 ^ n) * 90 ^ n := Nat.mul_le_mul_right _ hmul
      _ = 43 * (5235 ^ n * 90 ^ n) := by ac_rfl
      _ ≤ 43 * (203 ^ n * 2321 ^ n) := Nat.mul_le_mul_left 43 hpow
      _ = 2321 ^ n * (43 * 203 ^ n) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hscaled (Nat.pow_pos (by decide : 0 < 2321))

/-- The width-8 growth ratio `5235 / 2321` is strictly smaller than the width-7 ratio `148 / 65`. -/
theorem rate_eight_lt_seven : 5235 * 65 < 148 * 2321 := by decide

set_option exponentiation.threshold 512 in
/-- The width-8 growth rate satisfies `log₂(5235 / 2321) < 20 / 17`. -/
theorem rate_lt_20_17 : 5235 ^ 17 < 2 ^ 20 * 2321 ^ 17 := by decide

end Ruliology.CellularAutomata.Rule30TwoColumnEntropyEight
