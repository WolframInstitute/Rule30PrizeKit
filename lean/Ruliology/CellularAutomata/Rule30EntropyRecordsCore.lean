module

public import Ruliology.CellularAutomata.Rule30TwoColumnEntropy
public import Ruliology.CellularAutomata.Rule30SevenCellChannel
public import Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65
public import Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P0
public import Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P1
public import Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P2
public import Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P3

/-!
# A seven-cell cover for Rule 30 two-column words

For any column `a`, count the words seen in columns `a` and `a + 1` from time `0` through
`m` over all bi-infinite initial configurations. The 3,965-state certificate gives
`50 * 40 ^ m * twoColCount a (m + 1) ≤ 3087 * 91 ^ m` (`twoColCount_succ_le_91_40`).

`perron_dfa_word_count_bound` counts words in a partial deterministic automaton by
summing integer weights over outgoing labels. `strip7_perron_twoColCount_bound`
applies it to any sound seven-cell strip cover. The cover may admit extra words.
The coefficient `3087 / 50` retains the full precision of the certificate.

Rule 30 Prize Problems 1, 2, and 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EntropyRecordsCore

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30LeftRichness Rule30LeftRichnessStripCert Rule30TwoColumnEntropy
open Rule30Certificates.EntropyRecordsR65
open Ruliology.CellularAutomata.Rule30Certificates.TwoColumnEntropyEight renaming
  all128 → maskFull128, lo64 → maskFull64,
  loSw0 → ctrl0, hiSw0 → ctrl1_0, keep0 → stay0,
  loSw1 → ctrl1, hiSw1 → ctrl1_1, keep1 → stay1,
  loSw2 → ctrl2, hiSw2 → ctrl1_2, keep2 → stay2,
  loSw3 → ctrl3, hiSw3 → ctrl1_3, keep3 → stay3,
  loSw4 → ctrl4, hiSw4 → ctrl1_4, keep4 → stay4,
  loSw5 → ctrl5, hiSw5 → ctrl1_5, keep5 → stay5

/-! ### 1. General 3-symbol DFA word count and integer Perron-Frobenius bound -/

/-- Number of accepted length-`T` words starting from state `s` in a 3-symbol DFA
    (missing edge encoded as `0`, target state `v` encoded as `v + 1`). -/
def dfaWordCount (adj : Nat → Nat × Nat × Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | T + 1, s =>
    let (e0, e1, e2) := adj s
    (if e0 == 0 then 0 else dfaWordCount adj T (e0 - 1)) +
    (if e1 == 0 then 0 else dfaWordCount adj T (e1 - 1)) +
    (if e2 == 0 then 0 else dfaWordCount adj T (e2 - 1))

/-- Explicit list of `(center, or)` bit-pair traces of length `m` accepted from state `s`. -/
private def dfaPairList3 (adj : Nat → Nat × Nat × Nat) : Nat → Nat → List (List Bool × List Bool)
  | 0, _ => [([], [])]
  | m + 1, s =>
    let (e0, e1, e2) := adj s
    ((if e0 == 0 then [] else (dfaPairList3 adj m (e0 - 1)).map (fun p => (false :: p.1, false :: p.2))) ++
     (if e1 == 0 then [] else (dfaPairList3 adj m (e1 - 1)).map (fun p => (false :: p.1, true :: p.2)))) ++
    (if e2 == 0 then [] else (dfaPairList3 adj m (e2 - 1)).map (fun p => (true :: p.1, true :: p.2)))

private theorem dfaPairList3_length (adj : Nat → Nat × Nat × Nat) :
    ∀ m s, (dfaPairList3 adj m s).length = dfaWordCount adj m s
  | 0, _ => rfl
  | m + 1, s => by
    simp only [dfaPairList3, dfaWordCount, List.length_append]
    rcases adj s with ⟨e0, e1, e2⟩
    have h0 : (if e0 == 0 then ([] : List (List Bool × List Bool)) else
        (dfaPairList3 adj m (e0 - 1)).map (fun p => (false :: p.1, false :: p.2))).length =
        if e0 == 0 then 0 else dfaWordCount adj m (e0 - 1) := by
      cases (e0 == 0) <;> simp [dfaPairList3_length adj m]
    have h1 : (if e1 == 0 then ([] : List (List Bool × List Bool)) else
        (dfaPairList3 adj m (e1 - 1)).map (fun p => (false :: p.1, true :: p.2))).length =
        if e1 == 0 then 0 else dfaWordCount adj m (e1 - 1) := by
      cases (e1 == 0) <;> simp [dfaPairList3_length adj m]
    have h2 : (if e2 == 0 then ([] : List (List Bool × List Bool)) else
        (dfaPairList3 adj m (e2 - 1)).map (fun p => (true :: p.1, true :: p.2))).length =
        if e2 == 0 then 0 else dfaWordCount adj m (e2 - 1) := by
      cases (e2 == 0) <;> simp [dfaPairList3_length adj m]
    rw [h0, h1, h2]

/-- Integer Collatz-Wielandt / Perron-Frobenius bound for a 3-symbol DFA:
    if `adj` is closed on `0..N-1` and `p` satisfies `wMin ≤ p s` and
    `den * (∑_{c ∈ adj s} p c) ≤ num * p s` for every `s < N`, then for every `T` and `s < N`,
    `wMin * den ^ T * dfaWordCount adj T s ≤ num ^ T * p s`. -/
theorem perron_dfa_word_count_bound
    (N : Nat) (adj : Nat → Nat × Nat × Nat) (p : Nat → Nat) (wMin num den : Nat)
    (hclosed : ∀ s, s < N →
      let (e0, e1, e2) := adj s
      (e0 = 0 ∨ e0 - 1 < N) ∧ (e1 = 0 ∨ e1 - 1 < N) ∧ (e2 = 0 ∨ e2 - 1 < N))
    (hmin : ∀ s, s < N → wMin ≤ p s)
    (hperron : ∀ s, s < N →
      let (e0, e1, e2) := adj s
      den * ((if e0 == 0 then 0 else p (e0 - 1)) +
             (if e1 == 0 then 0 else p (e1 - 1)) +
             (if e2 == 0 then 0 else p (e2 - 1))) ≤ num * p s) :
    ∀ T s, s < N → wMin * den ^ T * dfaWordCount adj T s ≤ num ^ T * p s := by
  intro T
  induction T with
  | zero =>
    intro s hs
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul, dfaWordCount]
    exact hmin s hs
  | succ T ih =>
    intro s hs
    have hcl := hclosed s hs
    have hp  := hperron s hs
    dsimp only [dfaWordCount]
    rcases h_adj : adj s with ⟨e0, e1, e2⟩
    rw [h_adj] at hcl hp
    have h0 : wMin * den ^ T * (if e0 == 0 then 0 else dfaWordCount adj T (e0 - 1)) ≤
              num ^ T * (if e0 == 0 then 0 else p (e0 - 1)) := by
      cases he0 : (e0 == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : e0 ≠ 0 := by intro h; rw [h] at he0; exact Bool.noConfusion he0
        have hlt : e0 - 1 < N := by rcases hcl.1 with h | h; exact absurd h hne; exact h
        exact ih (e0 - 1) hlt
      · simp
    have h1 : wMin * den ^ T * (if e1 == 0 then 0 else dfaWordCount adj T (e1 - 1)) ≤
              num ^ T * (if e1 == 0 then 0 else p (e1 - 1)) := by
      cases he1 : (e1 == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : e1 ≠ 0 := by intro h; rw [h] at he1; exact Bool.noConfusion he1
        have hlt : e1 - 1 < N := by rcases hcl.2.1 with h | h; exact absurd h hne; exact h
        exact ih (e1 - 1) hlt
      · simp
    have h2 : wMin * den ^ T * (if e2 == 0 then 0 else dfaWordCount adj T (e2 - 1)) ≤
              num ^ T * (if e2 == 0 then 0 else p (e2 - 1)) := by
      cases he2 : (e2 == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : e2 ≠ 0 := by intro h; rw [h] at he2; exact Bool.noConfusion he2
        have hlt : e2 - 1 < N := by rcases hcl.2.2 with h | h; exact absurd h hne; exact h
        exact ih (e2 - 1) hlt
      · simp
    have hsum : wMin * den ^ T * ((if e0 == 0 then 0 else dfaWordCount adj T (e0 - 1)) +
                                  (if e1 == 0 then 0 else dfaWordCount adj T (e1 - 1)) +
                                  (if e2 == 0 then 0 else dfaWordCount adj T (e2 - 1))) ≤
                num ^ T * ((if e0 == 0 then 0 else p (e0 - 1)) +
                           (if e1 == 0 then 0 else p (e1 - 1)) +
                           (if e2 == 0 then 0 else p (e2 - 1))) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
    have hmul1 : den * (wMin * den ^ T * ((if e0 == 0 then 0 else dfaWordCount adj T (e0 - 1)) +
                                          (if e1 == 0 then 0 else dfaWordCount adj T (e1 - 1)) +
                                          (if e2 == 0 then 0 else dfaWordCount adj T (e2 - 1)))) ≤
                 den * (num ^ T * ((if e0 == 0 then 0 else p (e0 - 1)) +
                                   (if e1 == 0 then 0 else p (e1 - 1)) +
                                   (if e2 == 0 then 0 else p (e2 - 1)))) :=
      Nat.mul_le_mul_left den hsum
    have hmul2 : num ^ T * (den * ((if e0 == 0 then 0 else p (e0 - 1)) +
                                   (if e1 == 0 then 0 else p (e1 - 1)) +
                                   (if e2 == 0 then 0 else p (e2 - 1)))) ≤
                 num ^ T * (num * p s) :=
      Nat.mul_le_mul_left (num ^ T) hp
    have hlhs : wMin * den ^ (T + 1) * ((if e0 == 0 then 0 else dfaWordCount adj T (e0 - 1)) +
                                        (if e1 == 0 then 0 else dfaWordCount adj T (e1 - 1)) +
                                        (if e2 == 0 then 0 else dfaWordCount adj T (e2 - 1))) =
                den * (wMin * den ^ T * ((if e0 == 0 then 0 else dfaWordCount adj T (e0 - 1)) +
                                         (if e1 == 0 then 0 else dfaWordCount adj T (e1 - 1)) +
                                         (if e2 == 0 then 0 else dfaWordCount adj T (e2 - 1)))) := by
      rw [Nat.pow_succ]; ac_rfl
    have hrhs : num ^ (T + 1) * p s = num ^ T * (num * p s) := by
      rw [Nat.pow_succ]; ac_rfl
    have hcomm : den * (num ^ T * ((if e0 == 0 then 0 else p (e0 - 1)) +
                                   (if e1 == 0 then 0 else p (e1 - 1)) +
                                   (if e2 == 0 then 0 else p (e2 - 1)))) =
                 num ^ T * (den * ((if e0 == 0 then 0 else p (e0 - 1)) +
                                   (if e1 == 0 then 0 else p (e1 - 1)) +
                                   (if e2 == 0 then 0 else p (e2 - 1)))) := by
      ac_rfl
    rw [hlhs, hrhs]
    exact Nat.le_trans hmul1 (hcomm ▸ hmul2)

/-! ### 2. 7-cell Rule 30 strip soundness and bit-parallel butterfly monotonicity -/

open Ruliology.CellularAutomata.Rule30SevenCellChannel (nextStrip7 nextStrip7_code7 subMask_land_left subMask_shiftLeft subMask_shiftRight)
open Ruliology.CellularAutomata.Rule30SevenCellChannel renaming SubMask → bitSubset, subMask_of_land_eq → bitSubset_of_land_eq,
  subMask_lor → bitSubset_lor, code7 → pack7, code7_lt → pack7_lt, strip7 → eastStrip7

private theorem bfly_mono {a b c0 c1 stay sh : Nat} (h : bitSubset a b) :
    bitSubset (bfly a c0 c1 stay sh) (bfly b c0 c1 stay sh) :=
  bitSubset_lor
    (bitSubset_lor (subMask_land_left _ _ h) (subMask_shiftLeft _ (subMask_land_left _ _ h)))
    (subMask_shiftRight _ (subMask_land_left _ _ h))

private theorem spread64_mono {a b : Nat} (h : bitSubset a b) :
    bitSubset (spread64 a) (spread64 b) := by
  unfold spread64
  apply subMask_land_left; apply bitSubset_lor _ (subMask_shiftLeft _ _)
  all_goals
    apply subMask_land_left; apply bitSubset_lor _ (subMask_shiftLeft _ _)
    all_goals
      apply subMask_land_left; apply bitSubset_lor _ (subMask_shiftLeft _ _)
      all_goals
        apply subMask_land_left; apply bitSubset_lor _ (subMask_shiftLeft _ _)
        all_goals
          apply subMask_land_left; apply bitSubset_lor _ (subMask_shiftLeft _ _)
          all_goals
            apply subMask_land_left; apply bitSubset_lor _ (subMask_shiftLeft _ _)
            all_goals exact h

private theorem core64_mono {a b : Nat} (h : bitSubset a b) :
    bitSubset (core64 a) (core64 b) := by
  unfold core64
  cases a with
  | zero => intro k hk; simp at hk
  | succ a' =>
    cases b with
    | zero =>
      exfalso
      have ha0 : a' + 1 = 0 := Nat.eq_of_testBit_eq fun k => by
        cases hak : (a' + 1).testBit k
        · simp
        · have hbk := h k hak; simp at hbk
      omega
    | succ b' =>
      dsimp only
      apply spread64_mono
      have h0 : bitSubset ((a' + 1) ||| ((a' + 1) <<< 128)) ((b' + 1) ||| ((b' + 1) <<< 128)) :=
        bitSubset_lor h (subMask_shiftLeft _ h)
      have h1 := bfly_mono (c0 := ctrl0) (c1 := ctrl1_0) (stay := stay0) (sh := 1) h0
      have h2 := bfly_mono (c0 := ctrl1) (c1 := ctrl1_1) (stay := stay1) (sh := 2) h1
      have h3 := bfly_mono (c0 := ctrl2) (c1 := ctrl1_2) (stay := stay2) (sh := 4) h2
      have h4 := bfly_mono (c0 := ctrl3) (c1 := ctrl1_3) (stay := stay3) (sh := 8) h3
      have h5 := bfly_mono (c0 := ctrl4) (c1 := ctrl1_4) (stay := stay4) (sh := 16) h4
      have h6 := bfly_mono (c0 := ctrl5) (c1 := ctrl1_5) (stay := stay5) (sh := 32) h5
      have h7 := bitSubset_lor (subMask_land_left _ maskFull128 h6) (subMask_shiftRight 128 h6)
      exact bitSubset_lor (subMask_land_left _ maskFull64 h7) (subMask_shiftRight 64 h7)

private theorem stepE0_mono {a b : Nat} (h : bitSubset a b) : bitSubset (stepE0 a) (stepE0 b) :=
  bitSubset_lor (core64_mono (subMask_land_left _ _ h)) (subMask_shiftLeft _ (core64_mono (subMask_land_left _ _ h)))

private theorem stepE1_mono {a b : Nat} (h : bitSubset a b) : bitSubset (stepE1 a) (stepE1 b) :=
  subMask_shiftLeft _ (core64_mono (subMask_land_left _ _ h))

private theorem stepE2_mono {a b : Nat} (h : bitSubset a b) : bitSubset (stepE2 a) (stepE2 b) :=
  bitSubset_lor
    (bitSubset_lor (subMask_shiftLeft _ (core64_mono (subMask_land_left _ _ h)))
      (core64_mono (subMask_land_left _ _ h)))
    (core64_mono (subMask_land_left _ _ h))

private theorem singleton_bitSubset {q v : Nat} (hv : q.testBit v = true) :
    bitSubset (1 <<< v) q := by
  intro k hk
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hk
  have h0 : k - v = 0 := by
    cases hd : k - v with
    | zero => rfl
    | succ d => rw [hd, Nat.testBit_succ] at hk; simp at hk
  have heq : k = v := by omega
  rw [heq]; exact hv

private theorem pack7_bit0 (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    (pack7 b0 b1 b2 b3 b4 b5 b6 &&& 1 == 0) = (!b0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

private theorem eastStrip7_succ (y : Int → Bool) (t : Nat) :
    eastStrip7 y (t + 1) = nextStrip7 (evol y t 0) (eastStrip7 y t) (evol y t 8) := by
  unfold eastStrip7
  rw [nextStrip7_code7]
  rfl

private theorem stepE0_singleton_all :
    allRangeAux 7 0 (fun v =>
      if (v &&& 1) == 0 then
        (stepE0 (1 <<< v)).testBit (nextStrip7 false v false) &&
        (stepE0 (1 <<< v)).testBit (nextStrip7 false v true)
      else true) = true := by decide

private theorem stepE1_singleton_all :
    allRangeAux 7 0 (fun v =>
      if (v &&& 1) == 1 then
        (stepE1 (1 <<< v)).testBit (nextStrip7 false v false) &&
        (stepE1 (1 <<< v)).testBit (nextStrip7 false v true)
      else true) = true := by decide

private theorem stepE2_singleton_all :
    allRangeAux 7 0 (fun v =>
      (stepE2 (1 <<< v)).testBit (nextStrip7 true v false) &&
      (stepE2 (1 <<< v)).testBit (nextStrip7 true v true)) = true := by decide

private theorem maskFull128_all :
    allRangeAux 7 0 (fun v => maskFull128.testBit v) = true := by decide

private theorem stepE0_singleton {v : Nat} (hv : v < 128) (h0 : (v &&& 1) == 0) (b : Bool) :
    (stepE0 (1 <<< v)).testBit (nextStrip7 false v b) = true := by
  have h := allRangeAux_sound 7 0 _ stepE0_singleton_all v (Nat.zero_le _) hv
  simp only [h0, ↓reduceIte, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private theorem stepE1_singleton {v : Nat} (hv : v < 128) (h1 : (v &&& 1) == 1) (b : Bool) :
    (stepE1 (1 <<< v)).testBit (nextStrip7 false v b) = true := by
  have h := allRangeAux_sound 7 0 _ stepE1_singleton_all v (Nat.zero_le _) hv
  simp only [h1, ↓reduceIte, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private theorem stepE2_singleton {v : Nat} (hv : v < 128) (b : Bool) :
    (stepE2 (1 <<< v)).testBit (nextStrip7 true v b) = true := by
  have h := allRangeAux_sound 7 0 _ stepE2_singleton_all v (Nat.zero_le _) hv
  rw [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private theorem strip7_mem_dfaPairList3
    (N : Nat) (adj : Nat → Nat × Nat × Nat) (mask : Nat → Nat)
    (hclosed : ∀ s, s < N →
      let (e0, e1, e2) := adj s
      (e0 = 0 ∨ e0 - 1 < N) ∧ (e1 = 0 ∨ e1 - 1 < N) ∧ (e2 = 0 ∨ e2 - 1 < N))
    (hmask : ∀ s, s < N →
      let (e0, e1, e2) := adj s
      let q := mask s
      (if e0 == 0 then stepE0 q = 0 else (stepE0 q &&& mask (e0 - 1)) = stepE0 q) ∧
      (if e1 == 0 then stepE1 q = 0 else (stepE1 q &&& mask (e1 - 1)) = stepE1 q) ∧
      (if e2 == 0 then stepE2 q = 0 else (stepE2 q &&& mask (e2 - 1)) = stepE2 q))
    (y : Int → Bool) :
    ∀ m t s, s < N → (mask s).testBit (eastStrip7 y t) = true →
      (segment (fun i => evol y i 0) t m,
       segment (fun i => evol y i 0 || evol y i 1) t m) ∈ dfaPairList3 adj m s := by
  intro m
  induction m with
  | zero =>
    intro t s _ _
    simp [segment, dfaPairList3]
  | succ m ih =>
    intro t s hs hbit
    have hcl := hclosed s hs
    have hmk := hmask s hs
    rcases hadj : adj s with ⟨e0, e1, e2⟩
    rw [hadj] at hcl hmk
    have hvlt : eastStrip7 y t < 128 := pack7_lt _ _ _ _ _ _ _
    have hsub : bitSubset (1 <<< eastStrip7 y t) (mask s) := singleton_bitSubset hbit
    have hsucc : eastStrip7 y (t + 1) = nextStrip7 (evol y t 0) (eastStrip7 y t) (evol y t 8) :=
      eastStrip7_succ y t
    simp only [segment, dfaPairList3, hadj]
    cases hc : evol y t 0
    · cases hr : evol y t 1
      · -- (false, false) -> edge e0
        have hb0 : (eastStrip7 y t &&& 1) == 0 := by
          unfold eastStrip7; rw [pack7_bit0, hr]; rfl
        have hstep : (stepE0 (mask s)).testBit (eastStrip7 y (t + 1)) = true := by
          rw [hsucc, hc]
          exact stepE0_mono hsub _ (stepE0_singleton hvlt hb0 (evol y t 8))
        cases he0 : (e0 == 0)
        · have hne : e0 ≠ 0 := by intro h; rw [h] at he0; exact Bool.noConfusion he0
          have hlt' : e0 - 1 < N := by rcases hcl.1 with h | h; exact absurd h hne; exact h
          have hincl := hmk.1
          simp only [he0, Bool.false_eq_true, ↓reduceIte] at hincl
          have hbit' : (mask (e0 - 1)).testBit (eastStrip7 y (t + 1)) = true :=
            bitSubset_of_land_eq hincl _ hstep
          have hmem := ih (t + 1) (e0 - 1) hlt' hbit'
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨_, hmem, rfl⟩))
        · exfalso
          have hdead := hmk.1
          simp only [he0, ↓reduceIte] at hdead
          rw [hdead] at hstep; simp at hstep
      · -- (false, true) -> edge e1
        have hb1 : (eastStrip7 y t &&& 1) == 1 := by
          have hb0 := pack7_bit0 (evol y t 1) (evol y t 2) (evol y t 3) (evol y t 4)
            (evol y t 5) (evol y t 6) (evol y t 7)
          rw [hr] at hb0
          have hlt2 : (eastStrip7 y t &&& 1) < 2 := by
            have : (eastStrip7 y t &&& 1) = eastStrip7 y t % 2 := Nat.and_one_is_mod _
            omega
          have hne0 : (eastStrip7 y t &&& 1) ≠ 0 := by
            intro h; unfold eastStrip7 at h; rw [hr] at h; rw [h] at hb0; exact Bool.noConfusion hb0
          have heq1 : (eastStrip7 y t &&& 1) = 1 := by omega
          exact beq_iff_eq.mpr heq1
        have hstep : (stepE1 (mask s)).testBit (eastStrip7 y (t + 1)) = true := by
          rw [hsucc, hc]
          exact stepE1_mono hsub _ (stepE1_singleton hvlt hb1 (evol y t 8))
        cases he1 : (e1 == 0)
        · have hne : e1 ≠ 0 := by intro h; rw [h] at he1; exact Bool.noConfusion he1
          have hlt' : e1 - 1 < N := by rcases hcl.2.1 with h | h; exact absurd h hne; exact h
          have hincl := hmk.2.1
          simp only [he1, Bool.false_eq_true, ↓reduceIte] at hincl
          have hbit' : (mask (e1 - 1)).testBit (eastStrip7 y (t + 1)) = true :=
            bitSubset_of_land_eq hincl _ hstep
          have hmem := ih (t + 1) (e1 - 1) hlt' hbit'
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨_, hmem, rfl⟩))
        · exfalso
          have hdead := hmk.2.1
          simp only [he1, ↓reduceIte] at hdead
          rw [hdead] at hstep; simp at hstep
    · -- (true, true) -> edge e2
      have hstep : (stepE2 (mask s)).testBit (eastStrip7 y (t + 1)) = true := by
        rw [hsucc, hc]
        exact stepE2_mono hsub _ (stepE2_singleton hvlt (evol y t 8))
      cases he2 : (e2 == 0)
      · have hne : e2 ≠ 0 := by intro h; rw [h] at he2; exact Bool.noConfusion he2
        have hlt' : e2 - 1 < N := by rcases hcl.2.2 with h | h; exact absurd h hne; exact h
        have hincl := hmk.2.2
        simp only [he2, Bool.false_eq_true, ↓reduceIte] at hincl
        have hbit' : (mask (e2 - 1)).testBit (eastStrip7 y (t + 1)) = true :=
          bitSubset_of_land_eq hincl _ hstep
        have hmem := ih (t + 1) (e2 - 1) hlt' hbit'
        simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
      · exfalso
        have hdead := hmk.2.2
        simp only [he2, ↓reduceIte] at hdead
        rw [hdead] at hstep; simp at hstep

private def twoColCover3 (adj : Nat → Nat × Nat × Nat) (m : Nat) : List (List (Bool × Bool)) :=
  let ps := dfaPairList3 adj m 0
  ((ps.map fun p => decodeTwoCol false false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol false true p.1 p.2)) ++
  ((ps.map fun p => decodeTwoCol true false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol true true p.1 p.2))

/-- Reusable 7-cell strip subset-DFA soundness and integer Perron-Frobenius cover bound on
    `Rule30TwoColumnEntropy.twoColCount`: any closed 3-symbol DFA with 128-bit sound strip masks
    starting from `maskFull128` and integer Perron weights `wMin ≤ p s` with
    `den * ∑_{c ∈ adj s} p c ≤ num * p s` yields
    `wMin * den ^ m * twoColCount a (m + 1) ≤ 4 * num ^ m * p 0` for every column `a` and `m`. -/
theorem strip7_perron_twoColCount_bound
    (N : Nat) (adj : Nat → Nat × Nat × Nat) (mask p : Nat → Nat) (wMin num den : Nat)
    (hN : 0 < N)
    (hinit : mask 0 = maskFull128)
    (hclosed : ∀ s, s < N →
      let (e0, e1, e2) := adj s
      (e0 = 0 ∨ e0 - 1 < N) ∧ (e1 = 0 ∨ e1 - 1 < N) ∧ (e2 = 0 ∨ e2 - 1 < N))
    (hmask : ∀ s, s < N →
      let (e0, e1, e2) := adj s
      let q := mask s
      (if e0 == 0 then stepE0 q = 0 else (stepE0 q &&& mask (e0 - 1)) = stepE0 q) ∧
      (if e1 == 0 then stepE1 q = 0 else (stepE1 q &&& mask (e1 - 1)) = stepE1 q) ∧
      (if e2 == 0 then stepE2 q = 0 else (stepE2 q &&& mask (e2 - 1)) = stepE2 q))
    (hmin : ∀ s, s < N → wMin ≤ p s)
    (hperron : ∀ s, s < N →
      let (e0, e1, e2) := adj s
      den * ((if e0 == 0 then 0 else p (e0 - 1)) +
             (if e1 == 0 then 0 else p (e1 - 1)) +
             (if e2 == 0 then 0 else p (e2 - 1))) ≤ num * p s)
    (a : Int) (m : Nat) :
    wMin * den ^ m * twoColCount a (m + 1) ≤ 4 * num ^ m * p 0 := by
  have hcov : twoColCount a (m + 1) ≤ (twoColCover3 adj m).length := by
    apply twoColCount_le_cover
    intro x
    let y : Int → Bool := fun q => x (q + (a + 1))
    have hbit0 : (mask 0).testBit (eastStrip7 y 0) = true := by
      rw [hinit]
      exact allRangeAux_sound 7 0 _ maskFull128_all (eastStrip7 y 0) (Nat.zero_le _) (pack7_lt _ _ _ _ _ _ _)
    have hp : (segment (fun i => evol y i 0) 0 m,
               segment (fun i => evol y i 0 || evol y i 1) 0 m) ∈ dfaPairList3 adj m 0 :=
      strip7_mem_dfaPairList3 N adj mask hclosed hmask y m 0 0 hN hbit0
    have hrec : twoColWord a (m + 1) x =
        decodeTwoCol (evol y m (-1)) (evol y m 0)
          (segment (fun i => evol y i 0) 0 m)
          (segment (fun i => evol y i 0 || evol y i 1) 0 m) := by
      rw [twoColWord_eq_segNeg1]
      simpa [y] using (decodeTwoCol_evol y m 0).symm
    rw [hrec]
    unfold twoColCover3
    cases evol y m (-1) <;> cases evol y m 0
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hp, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hp, rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hp, rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hp, rfl⟩))
  have hlen : (twoColCover3 adj m).length = 4 * dfaWordCount adj m 0 := by
    simp only [twoColCover3, List.length_append, List.length_map, dfaPairList3_length]
    omega
  have hper := perron_dfa_word_count_bound N adj p wMin num den hclosed hmin hperron m 0 hN
  calc wMin * den ^ m * twoColCount a (m + 1)
      ≤ wMin * den ^ m * (4 * dfaWordCount adj m 0) := by
        rw [← hlen]; exact Nat.mul_le_mul_left _ hcov
    _ = 4 * (wMin * den ^ m * dfaWordCount adj m 0) := by ac_rfl
    _ ≤ 4 * (num ^ m * p 0) := Nat.mul_le_mul_left 4 hper
    _ = 4 * num ^ m * p 0 := by ac_rfl

/-! ### 3. Concrete 3,965-state 7-cell hybrid strip bound (`91 / 40 < 148 / 65`) -/

private theorem allRangeAux_step {d lo : Nat} {f : Nat → Bool}
    (h1 : allRangeAux d lo f = true)
    (h2 : allRangeAux d (lo + (1 <<< d)) f = true) :
    allRangeAux (d + 1) lo f = true := by
  unfold allRangeAux; rw [h1]; exact h2

private theorem r65_all_states_ok : allRangeAux 12 0 checkR65State = true :=
  allRangeAux_step
    (allRangeAux_step Rule30Certificates.EntropyRecordsR65P0.page_ok Rule30Certificates.EntropyRecordsR65P1.page_ok)
    (allRangeAux_step Rule30Certificates.EntropyRecordsR65P2.page_ok Rule30Certificates.EntropyRecordsR65P3.page_ok)

private theorem r65_count_raw (a : Int) (m : Nat) :
    2000 * 40 ^ m * twoColCount a (m + 1) ≤ 4 * 91 ^ m * 30870 := by
  have hall := allRangeAux_sound 12 0 checkR65State r65_all_states_ok
  have hble_false : ∀ s, s < r65N → Nat.ble r65N s = false := fun s hs => by
    cases h' : Nat.ble r65N s
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true h') (by omega)
  have hraw := strip7_perron_twoColCount_bound r65N adj65 mask65 p65 wMin65 91 40
    (by decide) mask65_zero
    (fun s hs => by
      have h := hall s (Nat.zero_le _) (by have : (1 <<< 12) = 4096 := rfl; unfold r65N at hs; omega)
      unfold checkR65State at h
      rw [hble_false s hs] at h
      simp only [Bool.and_eq_true] at h
      dsimp only [adj65]
      refine ⟨?_, ?_, ?_⟩
      · cases he0 : Nat.land (st65 s) 4095 with
        | zero => exact Or.inl rfl
        | succ e0' =>
          have h0 := h.1.1.1.1.1.1.1
          rw [he0] at h0
          have hle : e0' + 1 ≤ r65N := Nat.le_of_ble_eq_true h0
          exact Or.inr (by omega)
      · cases he1 : Nat.land (Nat.shiftRight (st65 s) 12) 4095 with
        | zero => exact Or.inl rfl
        | succ e1' =>
          have h1 := h.1.1.1.1.1.1.2
          rw [he1] at h1
          have hle : e1' + 1 ≤ r65N := Nat.le_of_ble_eq_true h1
          exact Or.inr (by omega)
      · cases he2 : Nat.land (Nat.shiftRight (st65 s) 24) 4095 with
        | zero => exact Or.inl rfl
        | succ e2' =>
          have h2 := h.1.1.1.1.1.2
          rw [he2] at h2
          have hle : e2' + 1 ≤ r65N := Nat.le_of_ble_eq_true h2
          exact Or.inr (by omega))
    (fun s hs => by
      have h := hall s (Nat.zero_le _) (by have : (1 <<< 12) = 4096 := rfl; unfold r65N at hs; omega)
      unfold checkR65State at h
      rw [hble_false s hs] at h
      simp only [Bool.and_eq_true] at h
      have hM0 := h.1.1.2
      have hM1 := h.1.2
      have hM2 := h.2
      dsimp only [adj65, stepE0, stepE1, stepE2, mask65] at *
      refine ⟨?_, ?_, ?_⟩
      · cases he0 : Nat.land (st65 s) 4095 with
        | zero => rw [he0] at hM0; exact Nat.eq_of_beq_eq_true hM0
        | succ e0' => rw [he0] at hM0; exact Nat.eq_of_beq_eq_true hM0
      · cases he1 : Nat.land (Nat.shiftRight (st65 s) 12) 4095 with
        | zero => rw [he1] at hM1; exact Nat.eq_of_beq_eq_true hM1
        | succ e1' => rw [he1] at hM1; exact Nat.eq_of_beq_eq_true hM1
      · cases he2 : Nat.land (Nat.shiftRight (st65 s) 24) 4095 with
        | zero => rw [he2] at hM2; exact Nat.eq_of_beq_eq_true hM2
        | succ e2' => rw [he2] at hM2; exact Nat.eq_of_beq_eq_true hM2)
    (fun s hs => by
      have h := hall s (Nat.zero_le _) (by have : (1 <<< 12) = 4096 := rfl; unfold r65N at hs; omega)
      unfold checkR65State at h
      rw [hble_false s hs] at h
      simp only [Bool.and_eq_true] at h
      exact Nat.le_of_ble_eq_true h.1.1.1.1.2)
    (fun s hs => by
      have h := hall s (Nat.zero_le _) (by have : (1 <<< 12) = 4096 := rfl; unfold r65N at hs; omega)
      unfold checkR65State at h
      rw [hble_false s hs] at h
      simp only [Bool.and_eq_true] at h
      have hle := Nat.le_of_ble_eq_true h.1.1.1.2
      dsimp only [adj65, p65] at *
      cases he0 : Nat.land (st65 s) 4095 <;>
      cases he1 : Nat.land (Nat.shiftRight (st65 s) 12) 4095 <;>
      cases he2 : Nat.land (Nat.shiftRight (st65 s) 24) 4095 <;>
      simp only [he0, he1, he2, beq_iff_eq, Nat.add_sub_cancel] at hle ⊢ <;>
      exact hle)
    a m
  rw [p65_zero] at hraw
  exact hraw

/-- Exact integer two-column word count bound from the 3,965-state 7-cell hybrid strip automaton:
    `50 * 40 ^ m * twoColCount a (m + 1) ≤ 3087 * 91 ^ m` for every column `a` and every `m`. -/
theorem twoColCount_succ_le_91_40 (a : Int) (m : Nat) :
    50 * 40 ^ m * twoColCount a (m + 1) ≤ 3087 * 91 ^ m := by
  have h := r65_count_raw a m
  have hl : 40 * (50 * 40 ^ m * twoColCount a (m + 1)) = 2000 * 40 ^ m * twoColCount a (m + 1) := by
    rw [show (2000 : Nat) = 40 * 50 by rfl]; ac_rfl
  have hr : 40 * (3087 * 91 ^ m) = 4 * 91 ^ m * 30870 := by
    have hc : 40 * 3087 = 4 * 30870 := rfl
    calc 40 * (3087 * 91 ^ m) = (40 * 3087) * 91 ^ m := by ac_rfl
      _ = (4 * 30870) * 91 ^ m := by rw [hc]
      _ = 4 * 91 ^ m * 30870 := by ac_rfl
  rw [← hl, ← hr] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

end Ruliology.CellularAutomata.Rule30EntropyRecordsCore
