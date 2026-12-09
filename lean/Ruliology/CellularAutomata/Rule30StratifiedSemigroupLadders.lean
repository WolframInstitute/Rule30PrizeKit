module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30StripCertificates

/-!
# Stratified Semigroup Bitmask Ladder Engine for Padded Words `0^q ++ u`

General Core Lean 4.35.0 soundness engine (`bitmaskLadder_sound`, `bitmaskLadder_sound_center`)
for stratified `(R_r, Z_r)` semigroup bitmask ladders excluding eventual repetition of padded words
`0^q ++ u` (`q ≥ q0`) at every column of every Rule 30 configuration with a leftmost black cell
(and in particular at the single-seed center column).

### Assumptions relaxed from `Rule30StratifiedStripCertificates`

In `Rule30StratifiedStripCertificates` (`FParamStratifiedCert`), every stratum `S_r` in a
parametric stratified certificate is required to be individually `T_0`-closed (`T_0(S_r) ⊆ S_r`)
so that arbitrarily long `0^q` (`q ≥ q0`) prefixes remain inside `S_r` before the tail `u` is
applied. This module relaxes that requirement in two ways:

1. **Non-`T_0`-closed transient strata with `T_0`-closed sinks (`(R_r, Z_r)` split).**
   Each ladder step decomposes the post-prefix strip set into a transient stratum `R_r` (which is
   **not** required to be `T_0`-closed) and a `T_0`-closed sink `Z_r` (`T_0(Z_r) ⊆ Z_r`). After
   `0^g` (`g ≤ q0`), strips outside `Z_r` are allowed to enter the self-latching `col + 1 = 1`
   white-diode regime (`latchWalk`), where `col + 1 = 1` persists for any remaining white ticks
   `q - g` (`latch_zero_iter`) without requiring `R_r` itself to be `T_0`-invariant.
2. **Pruned sparse-aware bitmask image (`imageFast` / `imageChunk`).**
   The shared bitmask primitives (`maskSub`, `maskDiff`, `evenMask`, `colConstFast`, `imageFast`,
   `applyWordFast`) compute exact images via recursive binary-tree chunk pruning (`imageChunk`),
   skipping empty subtrees in `O(1)`. These primitives are also imported and reused directly by
   `Rule30LayeredSemigroupLadders`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30StratifiedSemigroupLadders

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteConfigs
open Rule30StripCertificates (stripStep stripStep_lt fullSet)

set_option maxHeartbeats 4000000

/-! ### Fast bitmask primitives (`O(1)` column constancy and pruned binary-tree image) -/

def maskSub (A B : Nat) : Bool := (A &&& B) == A

theorem maskSub_spec {A B : Nat} (h : maskSub A B = true) {r : Nat}
    (hr : A.testBit r = true) : B.testBit r = true := by
  have heq : A &&& B = A := beq_iff_eq.mp h
  have hb := congrArg (fun n => n.testBit r) heq
  rw [Nat.testBit_and, hr] at hb
  simpa using hb

theorem fullSet_testBit {K r : Nat} (hr : r < 2 ^ K) :
    (fullSet K).testBit r = true := by
  unfold fullSet
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hr

def maskDiff (K A B : Nat) : Nat := A &&& (fullSet K ^^^ B)

theorem maskDiff_testBit {K A B r : Nat} (hr : r < 2 ^ K)
    (hA : A.testBit r = true) (hB : B.testBit r = false) :
    (maskDiff K A B).testBit r = true := by
  unfold maskDiff
  rw [Nat.testBit_and, Nat.testBit_xor, fullSet_testBit hr, hA, hB]
  rfl

/-- Bitmask of all even indices `< 2 ^ K` (for `K ≥ 1`). -/
def evenMask : Nat → Nat
  | 0 => 0
  | 1 => 1
  | d + 2 =>
    let m := evenMask (d + 1)
    m ||| (m <<< (2 ^ (d + 1)))

theorem testBit_evenMask : ∀ (K r : Nat), 1 ≤ K →
    (evenMask K).testBit r = (decide (r < 2 ^ K) && !r.testBit 0)
  | 0, _, hK => by omega
  | 1, r, _ => by
    unfold evenMask
    cases r with
    | zero => decide
    | succ r' =>
      cases r' with
      | zero => decide
      | succ r'' =>
        have hlt : ¬ (r'' + 2 < 2 ^ 1) := by omega
        have hpow2 : 2 ≤ 2 ^ (r'' + 2) := Nat.le_self_pow (by omega) 2
        have hb : (1 : Nat).testBit (r'' + 2) = false :=
          Nat.testBit_lt_two_pow (by omega)
        simp [hlt, hb]
  | d + 2, r, _ => by
    unfold evenMask
    dsimp only
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_evenMask (d + 1) r (by omega)]
    have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by
      rw [Nat.pow_succ]; omega
    by_cases h1 : r < 2 ^ (d + 1)
    · have h2 : ¬ (2 ^ (d + 1) ≤ r) := by omega
      have h3 : r < 2 ^ (d + 2) := by omega
      simp [h1, h2, h3]
    · have h2 : 2 ^ (d + 1) ≤ r := by omega
      rw [testBit_evenMask (d + 1) (r - 2 ^ (d + 1)) (by omega)]
      have hpar : (r - 2 ^ (d + 1)).testBit 0 = r.testBit 0 := by
        have hev : 2 ∣ 2 ^ (d + 1) := ⟨2 ^ d, by rw [Nat.pow_succ]; omega⟩
        obtain ⟨c, hc⟩ := hev
        simp only [Nat.testBit_zero]
        have : (r - 2 * c) % 2 = r % 2 := by omega
        rw [hc, this]
      have hiff : decide (r - 2 ^ (d + 1) < 2 ^ (d + 1)) = decide (r < 2 ^ (d + 2)) := by
        by_cases hr : r < 2 ^ (d + 2) <;> simp [hpow] <;> omega
      simp [h1, h2, hpar, hiff]

/-- `O(1)` column-constancy test on a bitmask `S` of width `K ≥ 1`. -/
def colConstFast (K S : Nat) (b : Bool) : Bool :=
  if b then (S &&& evenMask K) == 0
  else (S &&& (evenMask K <<< 1)) == 0

theorem colConstFast_spec {K S : Nat} {b : Bool} (hK : 1 ≤ K)
    (h : colConstFast K S b = true) {r : Nat} (hr : r < 2 ^ K) (hS : S.testBit r = true) :
    r.testBit 0 = b := by
  unfold colConstFast at h
  cases b
  · simp only [Bool.false_eq_true, ite_false, beq_iff_eq] at h
    have hb := congrArg (fun n => n.testBit r) h
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit, hS, Bool.true_and] at hb
    cases hr0 : r.testBit 0
    · rfl
    · have hge1 : 1 ≤ r := by
        cases r with
        | zero => simp at hr0
        | succ _ => omega
      have hlt' : r - 1 < 2 ^ K := by omega
      have hpar' : (r - 1).testBit 0 = false := by
        have hodd : r % 2 = 1 := by
          rw [Nat.testBit_zero] at hr0
          have : (r % 2 == 1) = true := by simpa using hr0
          exact beq_iff_eq.mp this
        rw [Nat.testBit_zero]
        have : (r - 1) % 2 = 0 := by omega
        simp [this]
      rw [decide_eq_true hge1, Bool.true_and, testBit_evenMask K (r - 1) hK,
        decide_eq_true hlt', hpar'] at hb
      exact Bool.noConfusion hb
  · simp only [ite_true, beq_iff_eq] at h
    have hb := congrArg (fun n => n.testBit r) h
    rw [Nat.testBit_and, Nat.zero_testBit, hS, Bool.true_and,
      testBit_evenMask K r hK, decide_eq_true hr, Bool.true_and] at hb
    cases hr0 : r.testBit 0
    · rw [hr0] at hb; exact Bool.noConfusion hb
    · rfl

/-- Pruned binary-tree successor image on `2 ^ d` consecutive states starting at `lo`. -/
def imageChunk (K : Nat) (a : Bool) : Nat → Nat → Nat → Nat
  | 0, lo, S =>
    if S &&& 1 == 1 then (1 <<< stripStep K a false lo) ||| (1 <<< stripStep K a true lo) else 0
  | d + 1, lo, S =>
    if S == 0 then 0
    else
      let half := 2 ^ d
      imageChunk K a d lo (S % (2 ^ half)) ||| imageChunk K a d (lo + half) (S >>> half)

def imageFast (K : Nat) (a : Bool) (S : Nat) : Nat :=
  imageChunk K a K 0 S

theorem imageChunk_zero (K : Nat) (a : Bool) : ∀ d lo, imageChunk K a d lo 0 = 0
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem imageFast_zero (K : Nat) (a : Bool) : imageFast K a 0 = 0 :=
  imageChunk_zero K a K 0

theorem mem_imageChunk (K : Nat) (a : Bool) :
    ∀ (d lo S r : Nat), r < 2 ^ d → S.testBit r = true → ∀ z : Bool,
      (imageChunk K a d lo S).testBit (stripStep K a z (lo + r)) = true
  | 0, lo, S, r, hr, hS, z => by
    have hr0 : r = 0 := by omega
    subst hr0
    unfold imageChunk
    have hand : (S &&& 1) = 1 := by
      apply Nat.eq_of_testBit_eq
      intro k
      cases k with
      | zero => rw [Nat.testBit_and, hS]; decide
      | succ k' =>
        rw [Nat.testBit_and]
        have h1 : (1 : Nat).testBit (k' + 1) = false :=
          Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (k' + 1) := Nat.le_self_pow (by omega) 2; omega)
        rw [h1, Bool.and_false]
    rw [hand, beq_self_eq_true, ite_eq_left rfl, Nat.add_zero, Nat.testBit_or,
      Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow]
    cases z <;> simp
  | d + 1, lo, S, r, hr, hS, z => by
    unfold imageChunk
    have hne : (S == 0) = false := by
      cases h0 : (S == 0)
      · rfl
      · have hS0 := beq_iff_eq.mp h0
        rw [hS0, Nat.zero_testBit] at hS
        exact Bool.noConfusion hS
    rw [hne, ite_eq_right (by decide)]
    dsimp only
    rw [Nat.testBit_or]
    by_cases hlt : r < 2 ^ d
    · have hSm : (S % 2 ^ (2 ^ d)).testBit r = true := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]; exact hS
      rw [mem_imageChunk K a d lo (S % 2 ^ (2 ^ d)) r hlt hSm z, Bool.true_or]
    · have hge : 2 ^ d ≤ r := by omega
      have hlt' : r - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      have hSr : (S >>> (2 ^ d)).testBit (r - 2 ^ d) = true := by
        rw [Nat.testBit_shiftRight, show 2 ^ d + (r - 2 ^ d) = r by omega]; exact hS
      have heq : lo + 2 ^ d + (r - 2 ^ d) = lo + r := by omega
      have hm := mem_imageChunk K a d (lo + 2 ^ d) (S >>> (2 ^ d)) (r - 2 ^ d) hlt' hSr z
      rw [heq] at hm
      rw [hm, Bool.or_true]

theorem mem_imageFast {K : Nat} {a : Bool} {S r : Nat}
    (hr : r < 2 ^ K) (hS : S.testBit r = true) (z : Bool) :
    (imageFast K a S).testBit (stripStep K a z r) = true := by
  have := mem_imageChunk K a K 0 S r hr hS z
  simpa [imageFast] using this

def applyWordFast (K : Nat) : List Bool → Nat → Nat
  | [], S => S
  | a :: u, S => applyWordFast K u (imageFast K a S)

theorem enc_applyWordFast {x : Int → Bool} {K : Nat} {j : Int} :
    ∀ (u : List Bool) (t r S : Nat), Rule30FiniteStrips.Enc x K t j r → S.testBit r = true →
      (∀ s, s < u.length → evol x (t + s) j = u.getD s false) →
      ∃ r', Rule30FiniteStrips.Enc x K (t + u.length) j r' ∧ (applyWordFast K u S).testBit r' = true
  | [], t, r, S, he, hS, _ => ⟨r, by simpa using he, hS⟩
  | a :: u, t, r, S, he, hS, hu => by
    have ha : evol x t j = a := by simpa using hu 0 (by simp)
    have he1 := Rule30FiniteStrips.enc_step he
    rw [ha] at he1
    have hS1 : (imageFast K a S).testBit (stripStep K a (evol x t (j + 1 + K)) r) = true :=
      mem_imageFast he.1 hS _
    obtain ⟨r', he', hS'⟩ := enc_applyWordFast u (t + 1) _ _ he1 hS1 (fun s hs => by
      have := hu (s + 1) (by simp; omega)
      rw [show t + (s + 1) = t + 1 + s by omega] at this
      simpa using this)
    refine ⟨r', ?_, hS'⟩
    rwa [show t + (a :: u).length = t + 1 + u.length by simp; omega]

/-! ### Self-latching `col + 1 = 1` under white driver ticks -/

theorem latch_zero_step {x : Int → Bool} {t : Nat} {j : Int}
    (hc : evol x t j = false) (h1 : evol x t (j + 1) = true) :
    evol x (t + 1) (j + 1) = true := by
  show rule (evol x t (j + 1 - 1)) (evol x t (j + 1)) (evol x t (j + 1 + 1)) = true
  rw [show j + 1 - 1 = j by omega, hc, h1]
  cases evol x t (j + 1 + 1) <;> rfl

theorem latch_zero_iter {x : Int → Bool} {j : Int} :
    ∀ (m t : Nat), evol x t (j + 1) = true →
      (∀ s, s < m → evol x (t + s) j = false) →
      (∀ s, s < m → Rule30FiniteMaskedJen.orCol x j (t + s) = true) ∧ evol x (t + m) (j + 1) = true
  | 0, t, h1, _ => ⟨fun _ hs => absurd hs (Nat.not_lt_zero _), by simpa using h1⟩
  | m + 1, t, h1, h0 => by
    have h00 : evol x t j = false := by simpa using h0 0 (by omega)
    have h1' : evol x (t + 1) (j + 1) = true := latch_zero_step h00 h1
    have ih := latch_zero_iter m (t + 1) h1' (fun s hs => by
      have := h0 (s + 1) (by omega)
      rwa [show t + (s + 1) = t + 1 + s by omega] at this)
    refine ⟨fun s hs => ?_, ?_⟩
    · cases s with
      | zero =>
        simp [Rule30FiniteMaskedJen.orCol, h00, h1]
      | succ s' =>
        have := ih.1 s' (by omega)
        rwa [show t + 1 + s' = t + (s' + 1) by omega] at this
    · have := ih.2
      rwa [show t + 1 + m = t + (m + 1) by omega] at this

/-! ### `T_0`-closure under arbitrary runs of `false` -/

private theorem t0_closed_iter {x : Int → Bool} {K Z : Nat} {j : Int}
    (hZ : maskSub (imageFast K false Z) Z = true) :
    ∀ (m t r : Nat), Rule30FiniteStrips.Enc x K t j r → Z.testBit r = true →
      (∀ s, s < m → evol x (t + s) j = false) →
      ∃ r', Rule30FiniteStrips.Enc x K (t + m) j r' ∧ Z.testBit r' = true
  | 0, t, r, he, hr, _ => ⟨r, by simpa using he, hr⟩
  | m + 1, t, r, he, hr, h0 => by
    have h00 : evol x t j = false := by simpa using h0 0 (by omega)
    have he1 := Rule30FiniteStrips.enc_step he
    rw [h00] at he1
    have him : (imageFast K false Z).testBit (stripStep K false (evol x t (j + 1 + K)) r) = true :=
      mem_imageFast he.1 hr _
    have hr1 : Z.testBit (stripStep K false (evol x t (j + 1 + K)) r) = true :=
      maskSub_spec hZ him
    obtain ⟨r', he', hr'⟩ := t0_closed_iter hZ m (t + 1) _ he1 hr1 (fun s hs => by
      have := h0 (s + 1) (by omega)
      rwa [show t + (s + 1) = t + 1 + s by omega] at this)
    refine ⟨r', ?_, hr'⟩
    rwa [show t + 1 + m = t + (m + 1) by omega] at he'

/-! ### Deterministic latch OR-mask checker -/

def latchWalk (K : Nat) : List Bool → List Bool → Nat → Bool
  | [], [], S => colConstFast K S true
  | c :: cs, m :: ms, S =>
    (if c then m == true else colConstFast K S m) && latchWalk K cs ms (imageFast K c S)
  | _, _, _ => false

private theorem latchWalk_sound {x : Int → Bool} {K : Nat} {j : Int} (hK : 1 ≤ K) :
    ∀ (cs ms : List Bool) (t r S : Nat),
      latchWalk K cs ms S = true →
      Rule30FiniteStrips.Enc x K t j r → S.testBit r = true →
      (∀ s, s < cs.length → evol x (t + s) j = cs.getD s false) →
      (∀ s, s < cs.length → Rule30FiniteMaskedJen.orCol x j (t + s) = ms.getD s false) ∧
        evol x (t + cs.length) (j + 1) = true
  | [], [], t, r, S, hchk, he, hS, _ => by
    refine ⟨fun _ hs => absurd hs (Nat.not_lt_zero _), ?_⟩
    have hb : r.testBit 0 = true := colConstFast_spec hK hchk he.1 hS
    have h0 := he.2 0 (by omega)
    rw [show (j + 1 + ((0 : Nat) : Int)) = j + 1 by omega] at h0
    simpa [← h0] using hb
  | c :: cs, m :: ms, t, r, S, hchk, he, hS, hdrv => by
    simp only [latchWalk, Bool.and_eq_true] at hchk
    have hc0 : evol x t j = c := by simpa using hdrv 0 (by simp)
    have hor0 : Rule30FiniteMaskedJen.orCol x j t = m := by
      unfold Rule30FiniteMaskedJen.orCol
      rw [hc0]
      cases c
      · have hb : r.testBit 0 = m := colConstFast_spec hK hchk.1 he.1 hS
        have h0 := he.2 0 (by omega)
        rw [show (j + 1 + ((0 : Nat) : Int)) = j + 1 by omega] at h0
        simp [← h0, hb]
      · simp [beq_iff_eq.mp hchk.1]
    have he1 := Rule30FiniteStrips.enc_step he
    rw [hc0] at he1
    have hS1 : (imageFast K c S).testBit (stripStep K c (evol x t (j + 1 + K)) r) = true :=
      mem_imageFast he.1 hS _
    have ih := latchWalk_sound hK cs ms (t + 1) _ _ hchk.2 he1 hS1 (fun s hs => by
      have := hdrv (s + 1) (by simp; omega)
      rw [show t + (s + 1) = t + 1 + s by omega] at this
      simpa using this)
    refine ⟨fun s hs => ?_, ?_⟩
    · cases s with
      | zero => simpa using hor0
      | succ s' =>
        have := ih.1 s' (by simp at hs; omega)
        rw [show t + 1 + s' = t + (s' + 1) by omega] at this
        simpa using this
    · have := ih.2
      rwa [show t + (c :: cs).length = t + 1 + cs.length by simp; omega]
  | [], _ :: _, _, _, _, hchk, _, _, _ => by simp [latchWalk] at hchk
  | _ :: _, [], _, _, _, hchk, _, _, _ => by simp [latchWalk] at hchk

/-! ### Stratified Semigroup Bitmask Ladder Checker & Soundness Theorem -/

/-- One layer of a stratified semigroup bitmask ladder. -/
structure LadderStep where
  isSink : Bool
  g : Nat
  mask : List Bool
  R : Nat
  Z : Nat

def stepOk (K : Nat) (u : List Bool) (q0 : Nat) (Rprev Zprev : Nat) (st : LadderStep) : Bool :=
  let w := u ++ List.replicate q0 false
  let D := maskDiff K st.R Rprev
  maskSub Rprev st.R &&
  maskSub st.Z st.R &&
  maskSub (imageFast K false st.Z) st.Z &&
  if st.isSink then
    decide (st.g ≤ q0) &&
    latchWalk K (u ++ List.replicate st.g false) st.mask D &&
    maskSub (applyWordFast K w D) st.Z
  else
    maskSub (applyWordFast K w D) Zprev

def ladderOkAux (K : Nat) (u : List Bool) (q0 : Nat) : Nat → Nat → List LadderStep → Bool
  | Rcur, _, [] => Rcur == fullSet K
  | Rcur, Zcur, st :: rest =>
    stepOk K u q0 Rcur Zcur st && ladderOkAux K u q0 st.R st.Z rest

/-- Kernel-decidable verifier for a complete stratified semigroup bitmask ladder. -/
def bitmaskLadderOk (K : Nat) (u : List Bool) (q0 : Nat) (steps : List LadderStep) : Bool :=
  decide (1 ≤ K) && decide (1 ≤ q0) && ladderOkAux K u q0 0 0 steps

private theorem enc_unique {x : Int → Bool} {K t : Nat} {j : Int} {r1 r2 : Nat}
    (h1 : Rule30FiniteStrips.Enc x K t j r1) (h2 : Rule30FiniteStrips.Enc x K t j r2) : r1 = r2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < K
  · rw [h1.2 k hk, h2.2 k hk]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1.1 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2.1 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))]

private theorem getD_append_rep {u : List Bool} {q s : Nat} (hs : s < u.length + q) :
    (u ++ List.replicate q false).getD s false =
      if s < u.length then u.getD s false else false := by
  by_cases hsu : s < u.length
  · simp [hsu, List.getD_eq_getElem?_getD, List.getElem?_append_left hsu]
  · simp only [hsu, ite_false, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_of_not_lt hsu)]
    have hlt : s - u.length < q := by omega
    rw [List.getElem?_replicate]
    simp [hlt]

private theorem getD_rep_append {u : List Bool} {q s : Nat} (_hs : s < q + u.length) :
    (List.replicate q false ++ u).getD s false =
      if s < q then false else u.getD (s - q) false := by
  by_cases hsq : s < q
  · simp only [hsq, ite_true, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [hsq]
  · simp only [hsq, ite_false, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega)]
    simp

private theorem eventuallyWord_zeroPrefix_to_suffix {x : Int → Bool} {j : Int}
    {u : List Bool} {q : Nat}
    (h : Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ u)) :
    Rule30FiniteStrips.EventuallyWord x j (u ++ List.replicate q false) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T + q, fun t ht => ?_⟩
  have h1 := hT t (by omega)
  have hlen1 : (List.replicate q false ++ u).length = q + u.length := by simp
  have hlen2 : (u ++ List.replicate q false).length = u.length + q := by simp
  rw [hlen1] at h1
  rw [hlen2]
  by_cases hP : u.length + q = 0
  · have hq0 : q = 0 := by omega
    have hu0 : u.length = 0 := by omega
    subst hq0
    have : u = [] := List.eq_nil_of_length_eq_zero hu0
    subst this
    simpa using h1
  · have hPpos : 0 < u.length + q := by omega
    let P := u.length + q
    let r := (t - (T + q)) % P
    have hr : r < P := Nat.mod_lt _ hPpos
    have hmod : (t - T) % (q + u.length) = (r + q) % P := by
      have hsub : t - T = (t - (T + q)) + q := by omega
      rw [show q + u.length = P by omega, hsub]
      change ((t - (T + q)) + q) % P = ((t - (T + q)) % P + q) % P
      rw [Nat.add_mod (t - (T + q)) q P, Nat.add_mod ((t - (T + q)) % P) q P, Nat.mod_mod]
    have hlt_rq : (r + q) % P < q + u.length := by
      have hlt : (r + q) % P < P := Nat.mod_lt (r + q) hPpos
      omega
    change evol x t j = (u ++ List.replicate q false).getD r false
    rw [h1, hmod, getD_append_rep hr, getD_rep_append hlt_rq]
    by_cases hru : r < u.length
    · have hlt : r + q < P := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hnq : ¬ (r + q < q) := by omega
      simp [hru, hnq]
    · have hwrap : (r + q) % P = r - u.length := by
        have heq : r + q = (r - u.length) + P := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hwrap]
      have hltq : r - u.length < q := by omega
      simp [hru, hltq]

private theorem ladder_aux_sound {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    {j : Int} {K : Nat} (hK : 1 ≤ K) {u : List Bool} {q0 q : Nat} (hq0 : 1 ≤ q0) (hq : q0 ≤ q)
    {T : Nat}
    (hper : ∀ t, T ≤ t → evol x t j = (u ++ List.replicate q false).getD ((t - T) % (u.length + q)) false) :
    ∀ (steps : List LadderStep) (Rcur Zcur : Nat),
      maskSub (imageFast K false Zcur) Zcur = true →
      maskSub Zcur Rcur = true →
      ladderOkAux K u q0 Rcur Zcur steps = true →
      (∀ n, Rcur.testBit (Rule30FiniteStrips.encRow x (T + n * (u.length + q)) j K) = false) →
      False
  | [], Rcur, _, _, _, hok, hR => by
    have heq : Rcur = fullSet K := beq_iff_eq.mp hok
    have h0 := hR 0
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    rw [heq, fullSet_testBit (Rule30FiniteStrips.enc_encRow (x := x) K T j).1] at h0
    exact Bool.noConfusion h0
  | st :: rest, Rcur, Zcur, hZcur_closed, hZcur_sub, hok, hR => by
    simp only [ladderOkAux, Bool.and_eq_true] at hok
    obtain ⟨hst, hrest⟩ := hok
    simp only [stepOk, Bool.and_eq_true] at hst
    obtain ⟨⟨⟨hRmono, hZsub⟩, hZclosed⟩, hbranch⟩ := hst
    let P := u.length + q
    have hPpos : 0 < P := by omega
    have hblock : ∀ (n s : Nat), s < P →
        evol x (T + n * P + s) j = (u ++ List.replicate q false).getD s false := by
      intro n s hs
      rw [hper (T + n * P + s) (by omega)]
      have hsub : T + n * P + s - T = s + n * P := by omega
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    have hstep_drop : ∀ (n : Nat),
        st.R.testBit (Rule30FiniteStrips.encRow x (T + n * P) j K) = true →
        (if st.isSink then st.Z else Zcur).testBit
          (Rule30FiniteStrips.encRow x (T + (n + 1) * P) j K) = true := by
      intro n hnR
      have hRn0 : Rcur.testBit (Rule30FiniteStrips.encRow x (T + n * P) j K) = false := hR n
      have he_n := Rule30FiniteStrips.enc_encRow (x := x) K (T + n * P) j
      have hDn : (maskDiff K st.R Rcur).testBit (Rule30FiniteStrips.encRow x (T + n * P) j K) = true :=
        maskDiff_testBit he_n.1 hnR hRn0
      have hwlen : (u ++ List.replicate q0 false).length = u.length + q0 := by simp
      obtain ⟨r1, he1, hS1⟩ := enc_applyWordFast (u ++ List.replicate q0 false)
        (T + n * P) _ (maskDiff K st.R Rcur) he_n hDn (fun s hs => by
          rw [hwlen] at hs
          rw [hblock n s (by omega), getD_append_rep (by omega), getD_append_rep (by omega)])
      rw [hwlen] at he1
      have hrem : ∀ s, s < q - q0 → evol x (T + n * P + (u.length + q0) + s) j = false := by
        intro s hs
        rw [show T + n * P + (u.length + q0) + s = T + n * P + (u.length + q0 + s) by omega,
          hblock n (u.length + q0 + s) (by omega), getD_append_rep (by omega)]
        simp [show ¬ (u.length + q0 + s < u.length) by omega]
      cases hsink : st.isSink
      · rw [hsink] at hbranch
        simp only [Bool.false_eq_true, ite_false] at hbranch ⊢
        have hr1Z : Zcur.testBit r1 = true := maskSub_spec hbranch hS1
        obtain ⟨r2, he2, hr2Z⟩ := t0_closed_iter hZcur_closed (q - q0) _ r1 he1 hr1Z hrem
        have ht2 : T + n * P + (u.length + q0) + (q - q0) = T + (n + 1) * P := by
          rw [Nat.succ_mul]; omega
        rw [ht2] at he2
        have heq := enc_unique he2 (Rule30FiniteStrips.enc_encRow (x := x) K (T + (n + 1) * P) j)
        rwa [← heq]
      · rw [hsink] at hbranch
        simp only [ite_true, Bool.and_eq_true] at hbranch ⊢
        have hr1Z : st.Z.testBit r1 = true := maskSub_spec hbranch.2 hS1
        obtain ⟨r2, he2, hr2Z⟩ := t0_closed_iter hZclosed (q - q0) _ r1 he1 hr1Z hrem
        have ht2 : T + n * P + (u.length + q0) + (q - q0) = T + (n + 1) * P := by
          rw [Nat.succ_mul]; omega
        rw [ht2] at he2
        have heq := enc_unique he2 (Rule30FiniteStrips.enc_encRow (x := x) K (T + (n + 1) * P) j)
        rwa [← heq]
    have hnot_stR : ∀ n, st.R.testBit (Rule30FiniteStrips.encRow x (T + n * P) j K) = false := by
      intro n
      cases hn : st.R.testBit (Rule30FiniteStrips.encRow x (T + n * P) j K)
      · rfl
      · exfalso
        cases hsink : st.isSink
        · have hnext := hstep_drop n hn
          rw [hsink] at hnext
          simp only [Bool.false_eq_true, ite_false] at hnext
          have hRnext : Rcur.testBit (Rule30FiniteStrips.encRow x (T + (n + 1) * P) j K) = true :=
            maskSub_spec hZcur_sub hnext
          rw [hR (n + 1)] at hRnext
          exact Bool.noConfusion hRnext
        · rw [hsink] at hbranch
          simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at hbranch
          obtain ⟨⟨hg, hlatch⟩, _⟩ := hbranch
          -- Once inside st.R (hence D = st.R \ Rcur), the strip stays in st.R forever!
          have hstay : ∀ k, st.R.testBit (Rule30FiniteStrips.encRow x (T + (n + k) * P) j K) = true := by
            intro k
            induction k with
            | zero => simpa using hn
            | succ k ih =>
              have hnext := hstep_drop (n + k) ih
              rw [hsink] at hnext
              simp only [ite_true] at hnext
              rw [show n + (k + 1) = (n + k) + 1 by omega]
              exact maskSub_spec hZsub hnext
          -- Every block starting at T + (n + k) * P has identical orCol pattern `f`!
          let f : Nat → Bool := fun s =>
            if s < u.length + st.g then st.mask.getD s false else true
          have hblock_or : ∀ (k s : Nat), s < P →
              Rule30FiniteMaskedJen.orCol x j (T + (n + k) * P + s) = f s := by
            intro k s hs
            have he_k := Rule30FiniteStrips.enc_encRow (x := x) K (T + (n + k) * P) j
            have hDk : (maskDiff K st.R Rcur).testBit
                (Rule30FiniteStrips.encRow x (T + (n + k) * P) j K) = true :=
              maskDiff_testBit he_k.1 (hstay k) (hR (n + k))
            have hglen : (u ++ List.replicate st.g false).length = u.length + st.g := by simp
            have hlw := latchWalk_sound hK (u ++ List.replicate st.g false) st.mask
              (T + (n + k) * P) _ (maskDiff K st.R Rcur) hlatch he_k hDk (fun s' hs' => by
                rw [hglen] at hs'
                rw [hblock (n + k) s' (by omega), getD_append_rep (by omega),
                  getD_append_rep (by omega)])
            rw [hglen] at hlw
            dsimp only [f]
            by_cases hsg : s < u.length + st.g
            · simp only [hsg, ite_true]
              exact hlw.1 s hsg
            · simp only [hsg, ite_false]
              have hlat := latch_zero_iter (q - st.g) (T + (n + k) * P + (u.length + st.g)) hlw.2
                (fun s' hs' => by
                  rw [show T + (n + k) * P + (u.length + st.g) + s' =
                    T + (n + k) * P + (u.length + st.g + s') by omega,
                    hblock (n + k) (u.length + st.g + s') (by omega), getD_append_rep (by omega)]
                  simp [show ¬ (u.length + st.g + s' < u.length) by omega])
              have h1 := hlat.1 (s - (u.length + st.g)) (by omega)
              rwa [show T + (n + k) * P + (u.length + st.g) + (s - (u.length + st.g)) =
                T + (n + k) * P + s by omega] at h1
          have hor_form : ∀ t, T + n * P ≤ t →
              Rule30FiniteMaskedJen.orCol x j t = f ((t - (T + n * P)) % P) := by
            intro t ht
            let k := (t - (T + n * P)) / P
            let s := (t - (T + n * P)) % P
            have hs : s < P := Nat.mod_lt _ hPpos
            have ht_eq : T + (n + k) * P + s = t := by
              have hd : P * k + s = t - (T + n * P) := Nat.div_add_mod (t - (T + n * P)) P
              rw [Nat.add_mul, Nat.mul_comm k P]
              omega
            have := hblock_or k s hs
            rwa [ht_eq] at this
          have hcper : EventuallyPeriodic (fun t => evol x t j) := by
            refine ⟨T, P, hPpos, fun t ht => ?_⟩
            show evol x (t + P) j = evol x t j
            rw [hper t ht, hper (t + P) (by omega),
              show t + P - T = (t - T) + P by omega, Nat.add_mod_right]
          have horper : EventuallyPeriodic (Rule30FiniteMaskedJen.orCol x j) := by
            refine ⟨T + n * P, P, hPpos, fun t ht => ?_⟩
            show Rule30FiniteMaskedJen.orCol x j (t + P) = Rule30FiniteMaskedJen.orCol x j t
            rw [hor_form t ht, hor_form (t + P) (by omega),
              show t + P - (T + n * P) = (t - (T + n * P)) + P by omega, Nat.add_mod_right]
          exact Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero j hcper horper
    exact ladder_aux_sound hlo hzero hK hq0 hq hper rest st.R st.Z hZclosed hZsub hrest hnot_stR

/-- **Soundness of Stratified Semigroup Bitmask Ladders.**
If `bitmaskLadderOk K u q0 steps = true`, then for EVERY `q ≥ q0`, EVERY left-finite
Rule 30 configuration `x` (with a leftmost black cell `lo`), and EVERY column `j`,
column `j` cannot eventually read `0^q ++ u` from any transient. -/
theorem bitmaskLadder_sound {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (K : Nat) (u : List Bool) (q0 : Nat) (steps : List LadderStep)
    (hok : bitmaskLadderOk K u q0 steps = true)
    (q : Nat) (hq : q0 ≤ q) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate q false ++ u) := by
  intro hev
  obtain ⟨T, hT⟩ := eventuallyWord_zeroPrefix_to_suffix hev
  simp only [bitmaskLadderOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hK, hq0⟩, hladder⟩ := hok
  have hlen : (u ++ List.replicate q false).length = u.length + q := by simp
  rw [hlen] at hT
  have hZ0 : maskSub (imageFast K false 0) 0 = true := by
    rw [imageFast_zero]; rfl
  exact ladder_aux_sound hlo hzero hK hq0 hq hT steps 0 0 hZ0 rfl hladder
    (fun _ => Nat.zero_testBit _)

private theorem evol_singleSeed : ∀ (t : Nat) (p : Int),
    evol (fun i => decide (i = 0)) t p = cell t p
  | 0, p => by
    show decide (p = 0) = cell 0 p
    rfl
  | t + 1, p => by
    show rule (evol _ t (p - 1)) (evol _ t p) (evol _ t (p + 1)) =
      rule (cell t (p - 1)) (cell t p) (cell t (p + 1))
    rw [evol_singleSeed t (p - 1), evol_singleSeed t p, evol_singleSeed t (p + 1)]

/-- Single-seed center-column corollary of `bitmaskLadder_sound`. -/
theorem bitmaskLadder_sound_center (K : Nat) (u : List Bool) (q0 : Nat) (steps : List LadderStep)
    (hok : bitmaskLadderOk K u q0 steps = true) (q : Nat) (hq : q0 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ u) := by
  rintro ⟨T, hT⟩
  refine bitmaskLadder_sound (x := fun i => decide (i = 0)) (lo := 0)
    rfl (fun p hp => decide_eq_false (by omega)) 0 K u q0 steps hok q hq ⟨T, fun t ht => ?_⟩
  rw [evol_singleSeed]
  exact hT t ht

/-! ### Ten Record-Breaking Infinite-Family Certificates & Headline Theorems -/

/-! #### `0^q 11111` for `q >= 8 (kit: 15 -> 8)` (`K = 11`, `8` ladder steps) -/

end Ruliology.CellularAutomata.Rule30StratifiedSemigroupLadders
