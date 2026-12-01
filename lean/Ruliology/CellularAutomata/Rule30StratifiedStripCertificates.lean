module

public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30WhiteEndNine
public import Ruliology.CellularAutomata.Rule30ParametricStripCertificates

/-!
# Stratified and bit-parallel parametric strip certificates for Rule 30

This module merges witnessed bit-parallel parametric strip certificates (`FParamCert`),
stratified bitmask-rank certificates (`StratifiedCert`), and parametric stratified rank
certificates (`FParamStratifiedCert`) for every column of every configuration with a
leftmost black cell.

## Contents
- `StratifiedCert` excludes `0^7 1` (period 8) and six other short words, combining with
  `FParamCert` tables for parametric tightenings.
- `FParamStratifiedCert` tightens pure black blocks `0^r 1^5` (`17 → 8`), `0^r 1^6`
  (`17 → 14`), and `0^r 1^8` (`17 → 16`), plus `stratParamTable` and `len7ParamTable`.
- `whiteParamTable` (22 families, `|u| ≤ 6`) and `blackParamTable` (19 families,
  `|u| ∈ {5, 6}`).

Strip encodings `EventuallyWordAt` / `EncAt` match `Rule30ParametricStripCertificates`; the
bit-set machinery follows `Rule30WhiteEndNine` / `Rule30StripCertificates`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30StratifiedStripCertificates

open Rule30Jen Rule30Prize Rule30Realization Rule30PeriodTwoSideways
open Rule30FiniteConfigs Rule30FiniteMaskedJen Rule30StripCertificates
-- Kit ties: `Rule30WhiteEndNine` and `Rule30ParametricStripCertificates` are imported;
-- strip encodings are identified with the parametric kit module below.

/-! ### List indexing lemmas for parametric words `List.replicate r a ++ u` -/

theorem getD_replicate (a : Bool) :
    ∀ (n s : Nat), s < n → (List.replicate n a).getD s false = a
  | 0, s, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, s + 1, h => getD_replicate a n s (by omega)

theorem getD_replicate_append_left (a : Bool) (u : List Bool) :
    ∀ (r s : Nat), s < r → (List.replicate r a ++ u).getD s false = a
  | 0, s, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | r + 1, s + 1, h => getD_replicate_append_left a u r s (by omega)

theorem getD_replicate_append_right (a : Bool) (u : List Bool) :
    ∀ (r s : Nat), (List.replicate r a ++ u).getD (r + s) false = u.getD s false
  | 0, s => by simp
  | r + 1, s => by
    rw [show r + 1 + s = (r + s) + 1 by omega]
    exact getD_replicate_append_right a u r s

theorem getD_take :
    ∀ (u : List Bool) (ψ s : Nat), s < ψ → (u.take ψ).getD s false = u.getD s false
  | [], _, _, _ => by simp
  | _ :: _, 0, s, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: u, ψ + 1, s + 1, h => getD_take u ψ s (by omega)

/-! ### Strip encodings in the evolution of an arbitrary configuration -/

/-- Column `j` of `evol x` equals `w` repeated from time `T` on. -/
def EventuallyWordAt (x : Int → Bool) (j : Int) (w : List Bool) : Prop :=
  ∃ T, ∀ t, T ≤ t → evol x t j = w.getD ((t - T) % w.length) false

/-- The single black cell at position `0`. -/
def seed0 (p : Int) : Bool := decide (p = 0)

theorem evol_seed0 : ∀ (t : Nat) (p : Int), evol seed0 t p = cell t p
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol seed0 t (p - 1)) (evol seed0 t p) (evol seed0 t (p + 1)) =
      rule (cell t (p - 1)) (cell t p) (cell t (p + 1))
    rw [evol_seed0 t (p - 1), evol_seed0 t p, evol_seed0 t (p + 1)]

theorem eventuallyWordAt_seed0_iff (w : List Bool) :
    EventuallyWordAt seed0 0 w ↔ EventuallyWord w := by
  unfold EventuallyWordAt EventuallyWord
  simp only [evol_seed0]

/-! ### Kit identification of strip encodings -/

theorem eventuallyWordAt_eq_parametric (x : Int → Bool) (j : Int) (w : List Bool) :
    EventuallyWordAt x j w ↔ Rule30ParametricStripCertificates.EventuallyWordAt x j w := Iff.rfl


/-- Strip encoding in `evol x`: `r < 2 ^ K` and bit `k < K` of `r` is `evol x t (j + 1 + k)`. -/
def EncAt (x : Int → Bool) (K t : Nat) (j : Int) (r : Nat) : Prop :=
  r < 2 ^ K ∧ ∀ k, k < K → r.testBit k = evol x t (j + 1 + k)

theorem encAt_eq_parametric (x : Int → Bool) (K t : Nat) (j : Int) (r : Nat) :
    EncAt x K t j r ↔ Rule30ParametricStripCertificates.EncAt x K t j r := Iff.rfl


theorem encAt_step {x : Int → Bool} {K t : Nat} {j : Int} {r : Nat} (h : EncAt x K t j r) :
    EncAt x K (t + 1) j (stripStep K (evol x t j) (evol x t (j + 1 + K)) r) := by
  refine ⟨stripStep_lt _ _ _ _, fun k hk => ?_⟩
  rw [testBit_stripStep K _ _ r h.1 k hk]
  show _ = rule (evol x t (j + 1 + (k : Int) - 1)) (evol x t (j + 1 + k)) (evol x t (j + 1 + k + 1))
  have hc : r.testBit k = evol x t (j + 1 + k) := h.2 k hk
  have hl : (if k = 0 then evol x t j else r.testBit (k - 1)) =
      evol x t (j + 1 + (k : Int) - 1) := by
    split
    · rename_i h0; subst h0; congr 1; omega
    · rename_i h0; rw [h.2 (k - 1) (by omega)]; congr 1; omega
  have hr : (if k + 1 = K then evol x t (j + 1 + K) else r.testBit (k + 1)) =
      evol x t (j + 1 + k + 1) := by
    split
    · rename_i h1; congr 1; omega
    · rename_i h1; rw [h.2 (k + 1) (by omega)]; congr 1; omega
  rw [hl, hc, hr]

/-- The integer encoding of the actual strip of `K` cells right of column `j` in `evol x t`. -/
def encRowAt (x : Int → Bool) (t : Nat) (j : Int) : Nat → Nat
  | 0 => 0
  | K + 1 => encRowAt x t j K ||| ((evol x t (j + 1 + K)).toNat <<< K)

theorem testBit_encRowAt (x : Int → Bool) (t : Nat) (j : Int) :
    ∀ K k, (encRowAt x t j K).testBit k = (decide (k < K) && evol x t (j + 1 + k))
  | 0, k => by simp [encRowAt]
  | K + 1, k => by
    rw [encRowAt, Nat.testBit_or, testBit_encRowAt x t j K k, Nat.testBit_shiftLeft, testBit_toNat]
    by_cases hk : k < K
    · simp [hk, show k < K + 1 by omega, show ¬ K ≤ k by omega]
    · by_cases hk' : k = K
      · subst hk'; simp
      · simp [hk, show ¬ k < K + 1 by omega, show k - K ≠ 0 by omega]

theorem encAt_encRowAt (x : Int → Bool) (K t : Nat) (j : Int) :
    EncAt x K t j (encRowAt x t j K) := by
  refine ⟨Nat.lt_pow_two_of_testBit _ fun i hi => ?_, fun k hk => ?_⟩
  · rw [testBit_encRowAt]; simp [show ¬ i < K by omega]
  · rw [testBit_encRowAt]; simp [hk]

/-- Bits `x < 2 ^ m` of an index with `x.testBit j`. -/
def bm (j : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => bm j m ||| ((if m = j then 2 ^ (2 ^ m) - 1 else bm j m) <<< 2 ^ m)

theorem testBit_bm (j : Nat) : ∀ m x, (bm j m).testBit x = (decide (x < 2 ^ m) && x.testBit j)
  | 0, x => by
    by_cases hx : x = 0
    · subst hx; simp [bm]
    · simp [bm]; omega
  | m + 1, x => by
    rw [bm, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_bm j m x]
    have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases hx : x < 2 ^ m
    · have hb : (2 ^ (m + 1) > x) := by omega
      simp [hx, hb, show ¬ (x ≥ 2 ^ m) by omega]
    · obtain ⟨y, rfl⟩ : ∃ y, x = 2 ^ m + y := ⟨x - 2 ^ m, by omega⟩
      have e1 : 2 ^ m + y - 2 ^ m = y := by omega
      simp only [hx, decide_false, Bool.false_and, Bool.false_or, e1,
        show 2 ^ m + y ≥ 2 ^ m by omega, decide_true, Bool.true_and]
      by_cases hmj : m = j
      · subst hmj
        rw [ite_eq_left rfl, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_add_eq]
        by_cases hy : y < 2 ^ m
        · simp [hy, Nat.testBit_lt_two_pow hy, show 2 ^ m + y < 2 ^ (m + 1) by omega]
        · simp [hy, show ¬ 2 ^ m + y < 2 ^ (m + 1) by omega]
      · rw [ite_eq_right hmj, testBit_bm j m y]
        by_cases hy : y < 2 ^ m
        · simp only [hy, decide_true, Bool.true_and, show 2 ^ m + y < 2 ^ (m + 1) by omega]
          by_cases hjm : j < m
          · rw [Nat.testBit_two_pow_add_gt hjm]
          · have hj : m < j := by omega
            have h1 : y < 2 ^ j := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
            have h2 : 2 ^ m + y < 2 ^ j := Nat.lt_of_lt_of_le (by omega : 2 ^ m + y < 2 ^ (m + 1))
              (Nat.pow_le_pow_right (by omega) (by omega))
            rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
        · simp [hy, show ¬ 2 ^ m + y < 2 ^ (m + 1) by omega]

theorem testBit_fullSet (n x : Nat) : (fullSet n).testBit x = decide (x < 2 ^ n) := by
  unfold fullSet; exact Nat.testBit_two_pow_sub_one _ _

theorem xor_two_pow_eq_add : ∀ (k x : Nat), x.testBit k = false → x ^^^ 2 ^ k = x + 2 ^ k
  | 0, x, h => by
    have h0 : x % 2 = 0 := by simp [Nat.testBit_zero] at h; omega
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp [Nat.testBit_zero]; omega
    | succ i =>
      have e : (x + 2 ^ 0) / 2 = x / 2 := by simp; omega
      rw [Nat.testBit_xor, Nat.testBit_succ x, Nat.testBit_succ (x + 2 ^ 0), e, Nat.testBit_two_pow]
      simp
  | k + 1, x, h => by
    have hk : (x / 2).testBit k = false := by rw [Nat.testBit_div_two]; exact h
    have ih := xor_two_pow_eq_add k (x / 2) hk
    apply Nat.eq_of_testBit_eq; intro i
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    cases i with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      simp only [Nat.testBit_zero, hp]
      have : (x + 2 * 2 ^ k) % 2 = x % 2 := by omega
      simp [this]
    | succ i =>
      have e : (x + 2 ^ (k + 1)) / 2 = x / 2 + 2 ^ k := by rw [hp]; omega
      rw [Nat.testBit_xor, Nat.testBit_succ x, Nat.testBit_succ (x + 2 ^ (k + 1)), e, ← ih,
        Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
      simp

theorem shl_mem {A y : Nat} (s : Nat) (hy : y.testBit s = false) (hA : A.testBit y = true) :
    (A <<< 2 ^ s).testBit (y ^^^ 2 ^ s) = true := by
  rw [xor_two_pow_eq_add s y hy, Nat.testBit_shiftLeft]
  simp [hA]

theorem shr_mem {A y : Nat} (s : Nat) (hy : y.testBit s = true) (hA : A.testBit y = true) :
    (A >>> 2 ^ s).testBit (y ^^^ 2 ^ s) = true := by
  rw [Nat.testBit_shiftRight]
  have h1 : (y ^^^ 2 ^ s).testBit s = false := by simp [Nat.testBit_xor, hy]
  have h2 := xor_two_pow_eq_add s _ h1
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
  rw [Nat.add_comm, ← h2]; exact hA

/-- One cell `k` of the strip, on extended indices: bit `K` holds the old value of cell `k + 1`. -/
def flipStep (K n k Lm T : Nat) : Nat :=
  (T &&& (fullSet n ^^^ Lm) &&& (fullSet n ^^^ bm k n) &&& (fullSet n ^^^ bm K n)) |||
  (((T &&& (fullSet n ^^^ Lm) &&& (fullSet n ^^^ bm k n) &&& bm K n) >>> 2 ^ K) <<< 2 ^ k) |||
  ((T &&& (fullSet n ^^^ Lm) &&& bm k n &&& (fullSet n ^^^ bm K n)) <<< 2 ^ K) |||
  (T &&& (fullSet n ^^^ Lm) &&& bm k n &&& bm K n) |||
  ((T &&& Lm &&& (fullSet n ^^^ bm k n) &&& (fullSet n ^^^ bm K n)) <<< 2 ^ k) |||
  ((T &&& Lm &&& (fullSet n ^^^ bm k n) &&& bm K n) >>> 2 ^ K) |||
  (((T &&& Lm &&& bm k n &&& (fullSet n ^^^ bm K n)) >>> 2 ^ k) <<< 2 ^ K) |||
  ((T &&& Lm &&& bm k n &&& bm K n) >>> 2 ^ k)

theorem mem_flipStep {K n k Lm T x : Nat} (hkK : k < K) (hK : K < n) (hx : x < 2 ^ n)
    (hT : T.testBit x = true) :
    ∃ x', (flipStep K n k Lm T).testBit x' = true ∧ ∀ i, x'.testBit i =
      if i = k then xor (Lm.testBit x) (x.testBit k || x.testBit K)
      else if i = K then x.testBit k else x.testBit i := by
  have hF : ∀ M, (fullSet n ^^^ M).testBit x = !M.testBit x := by
    intro M; rw [Nat.testBit_xor, testBit_fullSet]; simp [hx]
  have hk : (bm k n).testBit x = x.testBit k := by rw [testBit_bm]; simp [hx]
  have hKb : (bm K n).testBit x = x.testBit K := by rw [testBit_bm]; simp [hx]
  have hne : k ≠ K := by omega
  have hxk : ∀ i, (x ^^^ 2 ^ k).testBit i = (x.testBit i ^^ decide (i = k)) := by
    intro i; simp [Nat.testBit_xor, Nat.testBit_two_pow, eq_comm]
  have hxK : ∀ i, (x ^^^ 2 ^ K).testBit i = (x.testBit i ^^ decide (i = K)) := by
    intro i; simp [Nat.testBit_xor, Nat.testBit_two_pow, eq_comm]
  have hxkK : ∀ i, ((x ^^^ 2 ^ k) ^^^ 2 ^ K).testBit i =
      (x.testBit i ^^ decide (i = k) ^^ decide (i = K)) := by
    intro i; simp [Nat.testBit_xor, Nat.testBit_two_pow, eq_comm]
  have hxKk : ∀ i, ((x ^^^ 2 ^ K) ^^^ 2 ^ k).testBit i =
      (x.testBit i ^^ decide (i = K) ^^ decide (i = k)) := by
    intro i; simp [Nat.testBit_xor, Nat.testBit_two_pow, eq_comm]
  cases hl : Lm.testBit x <;> cases hc : x.testBit k <;> cases hu : x.testBit K
  · refine ⟨x, ?_, fun i => ?_⟩
    · have key : (T &&& (fullSet n ^^^ Lm) &&& (fullSet n ^^^ bm k n) &&& (fullSet n ^^^ bm K n)).testBit x
          = true := by simp only [Nat.testBit_and, hT, hF, hk, hKb, hl, hc, hu]; rfl
      unfold flipStep; simp only [Nat.testBit_or, key, Bool.true_or]
    · by_cases h1 : i = k
      · subst h1; simp [hc]
      · by_cases h2 : i = K
        · subst h2; simp [h1, hu]
        · simp [h1, h2]
  · refine ⟨(x ^^^ 2 ^ K) ^^^ 2 ^ k, ?_, fun i => ?_⟩
    · have key : (((T &&& (fullSet n ^^^ Lm) &&& (fullSet n ^^^ bm k n) &&& bm K n) >>> 2 ^ K)
          <<< 2 ^ k).testBit ((x ^^^ 2 ^ K) ^^^ 2 ^ k) = true := by
        apply shl_mem k (by rw [hxK]; simp [hc, hne])
        apply shr_mem K hu
        simp only [Nat.testBit_and, hT, hF, hk, hKb, hl, hc, hu]; rfl
      unfold flipStep; simp only [Nat.testBit_or, key, Bool.true_or, Bool.or_true]
    · rw [hxKk]
      by_cases h1 : i = k
      · subst h1; simp [hc, hne]
      · by_cases h2 : i = K
        · subst h2; simp [h1, hu]
        · simp [h1, h2]
  · refine ⟨x ^^^ 2 ^ K, ?_, fun i => ?_⟩
    · have key : ((T &&& (fullSet n ^^^ Lm) &&& bm k n &&& (fullSet n ^^^ bm K n)) <<< 2 ^ K).testBit
          (x ^^^ 2 ^ K) = true := by
        apply shl_mem K hu
        simp only [Nat.testBit_and, hT, hF, hk, hKb, hl, hc, hu]; rfl
      unfold flipStep; simp only [Nat.testBit_or, key, Bool.true_or, Bool.or_true]
    · rw [hxK]
      by_cases h1 : i = k
      · subst h1; simp [hc, hne]
      · by_cases h2 : i = K
        · subst h2; simp [h1, hu]
        · simp [h1, h2]
  · refine ⟨x, ?_, fun i => ?_⟩
    · have key : (T &&& (fullSet n ^^^ Lm) &&& bm k n &&& bm K n).testBit x = true := by
        simp only [Nat.testBit_and, hT, hF, hk, hKb, hl, hc, hu]; rfl
      unfold flipStep; simp only [Nat.testBit_or, key, Bool.true_or, Bool.or_true]
    · by_cases h1 : i = k
      · subst h1; simp [hc]
      · by_cases h2 : i = K
        · subst h2; simp [h1, hu]
        · simp [h1, h2]
  · refine ⟨x ^^^ 2 ^ k, ?_, fun i => ?_⟩
    · have key : ((T &&& Lm &&& (fullSet n ^^^ bm k n) &&& (fullSet n ^^^ bm K n)) <<< 2 ^ k).testBit
          (x ^^^ 2 ^ k) = true := by
        apply shl_mem k hc
        simp only [Nat.testBit_and, hT, hF, hk, hKb, hl, hc, hu]; rfl
      unfold flipStep; simp only [Nat.testBit_or, key, Bool.true_or, Bool.or_true]
    · rw [hxk]
      by_cases h1 : i = k
      · subst h1; simp [hc]
      · by_cases h2 : i = K
        · subst h2; simp [h1, hu]
        · simp [h1, h2]
  · refine ⟨x ^^^ 2 ^ K, ?_, fun i => ?_⟩
    · have key : ((T &&& Lm &&& (fullSet n ^^^ bm k n) &&& bm K n) >>> 2 ^ K).testBit
          (x ^^^ 2 ^ K) = true := by
        apply shr_mem K hu
        simp only [Nat.testBit_and, hT, hF, hk, hKb, hl, hc, hu]; rfl
      unfold flipStep; simp only [Nat.testBit_or, key, Bool.true_or, Bool.or_true]
    · rw [hxK]
      by_cases h1 : i = k
      · subst h1; simp [hc, hne]
      · by_cases h2 : i = K
        · subst h2; simp [h1, hu]
        · simp [h1, h2]
  · refine ⟨(x ^^^ 2 ^ k) ^^^ 2 ^ K, ?_, fun i => ?_⟩
    · have key : (((T &&& Lm &&& bm k n &&& (fullSet n ^^^ bm K n)) >>> 2 ^ k) <<< 2 ^ K).testBit
          ((x ^^^ 2 ^ k) ^^^ 2 ^ K) = true := by
        apply shl_mem K (by rw [hxk]; simp [hu, Ne.symm hne])
        apply shr_mem k hc
        simp only [Nat.testBit_and, hT, hF, hk, hKb, hl, hc, hu]; rfl
      unfold flipStep; simp only [Nat.testBit_or, key, Bool.true_or, Bool.or_true]
    · rw [hxkK]
      by_cases h1 : i = k
      · subst h1; simp [hc, hne]
      · by_cases h2 : i = K
        · subst h2; simp [h1, hu]
        · simp [h1, h2]
  · refine ⟨x ^^^ 2 ^ k, ?_, fun i => ?_⟩
    · have key : ((T &&& Lm &&& bm k n &&& bm K n) >>> 2 ^ k).testBit (x ^^^ 2 ^ k) = true := by
        apply shr_mem k hc
        simp only [Nat.testBit_and, hT, hk, hKb, hl, hc, hu]; rfl
      unfold flipStep; simp only [Nat.testBit_or, key, Bool.or_true]
    · rw [hxk]
      by_cases h1 : i = k
      · subst h1; simp [hc]
      · by_cases h2 : i = K
        · subst h2; simp [h1, hu]
        · simp [h1, h2]

def leftMask (n : Nat) (a : Bool) (k : Nat) : Nat :=
  if k = 0 then (if a then fullSet n else 0) else bm (k - 1) n

/-- Update the cells `k - 1, …, 0` (the cells `k, …, K - 1` are already updated). -/
def sweep (K : Nat) (a : Bool) : Nat → Nat → Nat
  | 0, T => T
  | k + 1, T => sweep K a k (flipStep K (K + 1) k (leftMask (K + 1) a k) T)

/-- **Bit-parallel image.** All successors of the strips in `S` (both values of the right
boundary), computed with `O(K)` operations on `2 ^ (K + 1)`-bit numbers. -/
def fimage (K : Nat) (a : Bool) (S : Nat) : Nat :=
  let T := sweep K a K ((S &&& fullSet K) ||| ((S &&& fullSet K) <<< 2 ^ K))
  (T ||| (T >>> 2 ^ K)) &&& fullSet K

/-- Bits of an extended index once cells `k, …, K - 1` hold the new strip `s` and bit `K` holds
the old cell `k` (the right boundary `z` while `k = K`). -/
def Spec (K k r s : Nat) (z : Bool) (x : Nat) : Prop :=
  ∀ i, x.testBit i = if i < k then r.testBit i else if i < K then s.testBit i
    else if i = K then (if k = K then z else r.testBit k) else false

theorem spec_lt {K k r s : Nat} {z : Bool} {x : Nat} (hk : k ≤ K) (h : Spec K k r s z x) :
    x < 2 ^ (K + 1) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [h i]; simp [show ¬ i < k by omega, show ¬ i < K by omega, show i ≠ K by omega]

theorem sweep_mem (K : Nat) (a : Bool) (r : Nat) (z : Bool) (hr : r < 2 ^ K) :
    ∀ k, k ≤ K → ∀ T x, T.testBit x = true → Spec K k r (stripStep K a z r) z x →
      ∃ x', (sweep K a k T).testBit x' = true ∧ Spec K 0 r (stripStep K a z r) z x'
  | 0, _, T, x, hT, hs => ⟨x, hT, hs⟩
  | k + 1, hk, T, x, hT, hs => by
    obtain ⟨x', hT', hb⟩ := mem_flipStep (Lm := leftMask (K + 1) a k) (by omega : k < K)
      (by omega : K < K + 1) (spec_lt hk hs) hT
    refine sweep_mem K a r z hr k (by omega) _ x' hT' (fun i => ?_)
    rw [hb i]
    have hl : (leftMask (K + 1) a k).testBit x = if k = 0 then a else r.testBit (k - 1) := by
      unfold leftMask
      by_cases h0 : k = 0
      · subst h0; cases a <;> simp [testBit_fullSet, spec_lt hk hs]
      · simp only [h0, ite_false, testBit_bm, spec_lt hk hs, decide_true, Bool.true_and, hs (k - 1)]
        simp [show k - 1 < k + 1 by omega]
    by_cases h1 : i = k
    · subst h1
      rw [ite_eq_left rfl, hl, hs i, hs K, testBit_stripStep K a z r hr i (by omega)]
      simp only [show i < i + 1 by omega, ite_true, show ¬ K < i + 1 by omega, show ¬ K < K by omega,
        ite_false, show ¬ i < i by omega, show i < K by omega, ite_true]
      unfold rule
      by_cases h2 : i + 1 = K
      · simp [h2]
      · simp [h2]
    · rw [ite_eq_right h1]
      by_cases h2 : i = K
      · subst h2
        rw [ite_eq_left rfl, hs k]
        simp [show k < k + 1 by omega, show ¬ i < k by omega, show k ≠ i by omega]
      · rw [ite_eq_right h2, hs i]
        by_cases h3 : i < k
        · simp [h3, show i < k + 1 by omega]
        · simp [h3, show ¬ i < k + 1 by omega, h2]

/-- **Soundness of the bit-parallel image**: each successor of a strip in `S` is in `fimage K a S`. -/
theorem fimage_mem {K : Nat} {a : Bool} {S r : Nat} (hr : r < 2 ^ K) (hS : S.testBit r = true)
    (z : Bool) : (fimage K a S).testBit (stripStep K a z r) = true := by
  have hS' : (S &&& fullSet K).testBit r = true := by
    rw [Nat.testBit_and, hS, testBit_fullSet]; simp [hr]
  have hrK : r.testBit K = false := Nat.testBit_lt_two_pow hr
  -- the extended start index
  obtain ⟨x0, hx0, hs0⟩ : ∃ x0, ((S &&& fullSet K) ||| ((S &&& fullSet K) <<< 2 ^ K)).testBit x0 = true ∧
      Spec K K r (stripStep K a z r) z x0 := by
    cases z
    · refine ⟨r, by rw [Nat.testBit_or, hS', Bool.true_or], fun i => ?_⟩
      by_cases h1 : i < K
      · simp [h1]
      · simp only [h1, ite_false, ite_true]
        by_cases h2 : i = K
        · subst h2; simp [hrK]
        · simp only [h2, ite_false]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))
    · refine ⟨r ^^^ 2 ^ K, ?_, fun i => ?_⟩
      · rw [Nat.testBit_or, shl_mem K hrK hS', Bool.or_true]
      · rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases h1 : i < K
        · simp [h1, show K ≠ i by omega]
        · simp only [h1, ite_false, ite_true]
          by_cases h2 : i = K
          · subst h2; simp [hrK]
          · simp only [h2, ite_false, show (K = i) = False from propext ⟨fun h => h2 h.symm, False.elim⟩,
              decide_false, Bool.xor_false]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨x, hx, hs⟩ := sweep_mem K a r z hr K (Nat.le_refl K) _ x0 hx0 hs0
  have hlt := stripStep_lt K a z r
  have hsK : ∀ i, K ≤ i → (stripStep K a z r).testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hi))
  unfold fimage
  simp only
  rw [Nat.testBit_and, testBit_fullSet, Nat.testBit_or, Nat.testBit_shiftRight]
  simp only [hlt, decide_true, Bool.and_true]
  cases hb : x.testBit K
  · have : x = stripStep K a z r := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases h1 : i < K
      · rw [hs i]; simp [h1]
      · by_cases h2 : i = K
        · subst h2; rw [hb, hsK i (Nat.le_refl i)]
        · rw [hs i]; simp [h1, h2, hsK i (by omega)]
    rw [← this, hx, Bool.true_or]
  · have : 2 ^ K + stripStep K a z r = x := by
      rw [Nat.add_comm, ← xor_two_pow_eq_add K _ (hsK K (Nat.le_refl K))]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases h1 : i < K
      · rw [hs i]; simp [h1, show K ≠ i by omega]
      · by_cases h2 : i = K
        · subst h2; rw [hb, hsK i (Nat.le_refl i)]; simp
        · rw [hs i]; simp [h1, h2, hsK i (by omega), show K ≠ i by omega]
    rw [this, hx, Bool.or_true]

/-! ### Part 0: Bit-parallel strip helpers (`fimage`) -/

/-- Subset check on bitmasks: `A ⊆ B` iff `A &&& B = A`. -/
def subMask (A B : Nat) : Bool := decide (A &&& B = A)

theorem subMask_mem {A B r : Nat} (hsub : subMask A B = true) (hA : A.testBit r = true) :
    B.testBit r = true := by
  have heq : A &&& B = A := of_decide_eq_true hsub
  have hbit := congrArg (fun n : Nat => n.testBit r) heq
  rw [Nat.testBit_and, hA, Bool.true_and] at hbit
  exact hbit

/-- Apply `fimage K` sequentially along a word `w`. -/
def fApplyWord (K : Nat) : List Bool → Nat → Nat
  | [], S => S
  | a :: w, S => fApplyWord K w (fimage K a S)

/-- Apply `fimage K a` `n` times. -/
def fIterN (K : Nat) (a : Bool) : Nat → Nat → Nat
  | 0, S => S
  | n + 1, S => fIterN K a n (fimage K a S)

/-- Apply `fApplyWord K w` `k` times. -/
def fIterW (K : Nat) (w : List Bool) : Nat → Nat → Nat
  | 0, S => S
  | k + 1, S => fIterW K w k (fApplyWord K w S)

/-- Bitmask of all odd strips (`bit 0 = 1`) below `2 ^ K`. -/
def oddMask (K : Nat) : Nat := bm 0 K

/-- Bitmask of all even strips (`bit 0 = 0`) below `2 ^ K`. -/
def evenMask (K : Nat) : Nat := fullSet K ^^^ bm 0 K

/-- True iff all strips in `S` (below `2 ^ K`) have `bit 0 = false` (all even). -/
def allBit0False (K S : Nat) : Bool := decide (S &&& oddMask K = 0)

/-- True iff all strips in `S` (below `2 ^ K`) have `bit 0 = true` (all odd). -/
def allBit0True (K S : Nat) : Bool := decide (S &&& evenMask K = 0)

/-- True iff `bit 0` is constant across all strips in `S` below `2 ^ K`. -/
def constBit0 (K S : Nat) : Bool := allBit0False K S || allBit0True K S

theorem constBit0_exists (K S : Nat) (hc : constBit0 K S = true) :
    ∃ b : Bool, ∀ r, r < 2 ^ K → S.testBit r = true → r.testBit 0 = b := by
  unfold constBit0 at hc
  cases hf : allBit0False K S with
  | true =>
    refine ⟨false, fun r hr hS => ?_⟩
    have heq : S &&& oddMask K = 0 := of_decide_eq_true hf
    have hbit := congrArg (fun n : Nat => n.testBit r) heq
    rw [Nat.testBit_and, hS, Bool.true_and, oddMask, testBit_bm, decide_eq_true hr,
      Bool.true_and, Nat.zero_testBit] at hbit
    exact hbit
  | false =>
    rw [hf, Bool.false_or] at hc
    refine ⟨true, fun r hr hS => ?_⟩
    have heq : S &&& evenMask K = 0 := of_decide_eq_true hc
    have hbit := congrArg (fun n : Nat => n.testBit r) heq
    rw [Nat.testBit_and, hS, Bool.true_and, evenMask, Nat.testBit_xor, testBit_fullSet,
      testBit_bm, decide_eq_true hr, Bool.true_and, Nat.zero_testBit] at hbit
    cases hr0 : r.testBit 0 with
    | true => rfl
    | false => rw [hr0] at hbit; cases hbit

theorem encAt_fApplyWord {x : Int → Bool} {K : Nat} {j : Int} :
    ∀ (u : List Bool) (t r S : Nat), EncAt x K t j r → S.testBit r = true →
      (∀ s, s < u.length → evol x (t + s) j = u.getD s false) →
      ∃ r', EncAt x K (t + u.length) j r' ∧ (fApplyWord K u S).testBit r' = true
  | [], t, r, S, he, hS, _ => ⟨r, he, hS⟩
  | a :: u, t, r, S, he, hS, hu => by
    have ha : evol x t j = a := by simpa using hu 0 (by simp)
    have he1 := encAt_step he
    rw [ha] at he1
    have hS1 : (fimage K a S).testBit (stripStep K a (evol x t (j + 1 + K)) r) = true :=
      fimage_mem he.1 hS _
    obtain ⟨r', he', hS'⟩ := encAt_fApplyWord u (t + 1) _ _ he1 hS1 (fun s hs => by
      have := hu (s + 1) (by simp; omega)
      rw [show t + (s + 1) = t + 1 + s by omega] at this
      simpa using this)
    refine ⟨r', ?_, hS'⟩
    rw [show t + (a :: u).length = t + 1 + u.length by simp; omega]
    exact he'

theorem encAt_fIterN {x : Int → Bool} {K : Nat} {j : Int} (a : Bool) :
    ∀ (n t r S : Nat), EncAt x K t j r → S.testBit r = true →
      (∀ s, s < n → evol x (t + s) j = a) →
      ∃ r', EncAt x K (t + n) j r' ∧ (fIterN K a n S).testBit r' = true
  | 0, t, r, S, he, hS, _ => ⟨r, he, hS⟩
  | n + 1, t, r, S, he, hS, ha => by
    have h0 : evol x t j = a := by simpa using ha 0 (by omega)
    have he1 := encAt_step he
    rw [h0] at he1
    have hS1 : (fimage K a S).testBit (stripStep K a (evol x t (j + 1 + K)) r) = true :=
      fimage_mem he.1 hS _
    obtain ⟨r', he', hS'⟩ := encAt_fIterN a n (t + 1) _ _ he1 hS1 (fun s hs => by
      have := ha (s + 1) (by omega)
      rw [show t + (s + 1) = t + 1 + s by omega] at this
      exact this)
    refine ⟨r', ?_, hS'⟩
    rw [show t + (n + 1) = t + 1 + n by omega]
    exact he'

theorem encAt_closed_run {x : Int → Bool} {K : Nat} {j : Int} (a : Bool) (W : Nat)
    (hclosed : subMask (fimage K a W) W = true) :
    ∀ (d t r : Nat), EncAt x K t j r → W.testBit r = true →
      (∀ s, s < d → evol x (t + s) j = a) →
      ∃ r', EncAt x K (t + d) j r' ∧ W.testBit r' = true
  | 0, t, r, he, hW, _ => ⟨r, he, hW⟩
  | d + 1, t, r, he, hW, ha => by
    have h0 : evol x t j = a := by simpa using ha 0 (by omega)
    have he1 := encAt_step he
    rw [h0] at he1
    have hW1 : W.testBit (stripStep K a (evol x t (j + 1 + K)) r) = true :=
      subMask_mem hclosed (fimage_mem he.1 hW _)
    obtain ⟨r', he', hW'⟩ := encAt_closed_run a W hclosed d (t + 1) _ he1 hW1 (fun s hs => by
      have := ha (s + 1) (by omega)
      rw [show t + (s + 1) = t + 1 + s by omega] at this
      exact this)
    refine ⟨r', ?_, hW'⟩
    rw [show t + (d + 1) = t + 1 + d by omega]
    exact he'

theorem encAt_ge_run {x : Int → Bool} {K : Nat} {j : Int} (a : Bool) (r0 S W : Nat)
    (hentry : subMask (fIterN K a r0 S) W = true)
    (hclosed : subMask (fimage K a W) W = true)
    {r t r_st : Nat} (hr : r0 ≤ r) (he : EncAt x K t j r_st) (hS : S.testBit r_st = true)
    (ha : ∀ s, s < r → evol x (t + s) j = a) :
    ∃ r', EncAt x K (t + r) j r' ∧ W.testBit r' = true := by
  obtain ⟨r1, he1, h1⟩ := encAt_fIterN a r0 t r_st S he hS (fun s hs => ha s (by omega))
  have hW1 : W.testBit r1 = true := subMask_mem hentry h1
  obtain ⟨r', he', hW'⟩ := encAt_closed_run a W hclosed (r - r0) (t + r0) r1 he1 hW1 (fun s hs => by
    have := ha (r0 + s) (by omega)
    rw [show t + r0 + s = t + (r0 + s) by omega]
    exact this)
  refine ⟨r', ?_, hW'⟩
  rw [show t + r = t + r0 + (r - r0) by omega]
  exact he'

theorem encAt_fIterW {x : Int → Bool} {K : Nat} {j : Int} (w : List Bool) :
    ∀ (k t r S : Nat), EncAt x K t j r → S.testBit r = true →
      (∀ m s, m < k → s < w.length → evol x (t + m * w.length + s) j = w.getD s false) →
      ∃ r', EncAt x K (t + k * w.length) j r' ∧ (fIterW K w k S).testBit r' = true
  | 0, t, r, S, he, hS, _ => ⟨r, by simpa using he, hS⟩
  | k + 1, t, r, S, he, hS, hw => by
    obtain ⟨r1, he1, hS1⟩ := encAt_fApplyWord w t r S he hS (fun s hs => by
      simpa using hw 0 s (by omega) hs)
    obtain ⟨r', he', hS'⟩ := encAt_fIterW w k (t + w.length) r1 _ he1 hS1 (fun m s hm hs => by
      rw [show t + w.length + m * w.length + s = t + (m + 1) * w.length + s by
        rw [Nat.succ_mul]; omega]
      exact hw (m + 1) s (by omega) hs)
    refine ⟨r', ?_, hS'⟩
    rw [show t + (k + 1) * w.length = t + w.length + k * w.length by rw [Nat.succ_mul]; omega]
    exact he'

/-! ### Part 1: Witnessed Bit-Parallel Parametric Strip Certificates (`FParamCert`) -/

/-- A witnessed bit-parallel parametric certificate for the infinite family `a^r ++ u` (`r ≥ r0`). -/
structure FParamCert where
  a : Bool
  r0 : Nat
  u : List Bool
  K : Nat
  warmups : List Nat
  wInv : Nat

/-- Check constant `bit 0` on `n` consecutive `false`-steps starting from `S`. -/
def checkWhiteSteps (K : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, S => constBit0 K S && checkWhiteSteps K n (fimage K false S)

theorem checkWhiteSteps_ok (K : Nat) :
    ∀ (n S s : Nat), checkWhiteSteps K n S = true → s < n →
      constBit0 K (fIterN K false s S) = true
  | 0, _, _, _, hs => absurd hs (Nat.not_lt_zero _)
  | n + 1, S, 0, hc, _ => by
    unfold checkWhiteSteps at hc
    rw [Bool.and_eq_true] at hc
    exact hc.1
  | n + 1, S, s + 1, hc, hs => by
    unfold checkWhiteSteps at hc
    rw [Bool.and_eq_true] at hc
    exact checkWhiteSteps_ok K n (fimage K false S) s hc.2 (by omega)

/-- Check constant `bit 0` at every white phase along word `w` starting from `S`. -/
def checkWordConst (K : Nat) : List Bool → Nat → Bool
  | [], _ => true
  | b :: w, S => (if b then true else constBit0 K S) && checkWordConst K w (fimage K b S)

theorem checkWordConst_ok (K : Nat) :
    ∀ (w : List Bool) (S s : Nat), checkWordConst K w S = true → s < w.length →
      w.getD s false = false → constBit0 K (fApplyWord K (w.take s) S) = true
  | [], _, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | b :: w, S, 0, hc, _, hb => by
    have hb' : b = false := by simpa using hb
    subst hb'
    unfold checkWordConst at hc
    rw [Bool.and_eq_true] at hc
    simpa [fApplyWord] using hc.1
  | b :: w, S, s + 1, hc, hs, hb => by
    unfold checkWordConst at hc
    rw [Bool.and_eq_true] at hc
    have hih := checkWordConst_ok K w (fimage K b S) s hc.2 (by simp at hs; omega) (by simpa using hb)
    simpa [List.take_succ_cons, fApplyWord] using hih

/-- Run the warm-up stage chain, returning `some S_inv` iff every warm-up witness passes. -/
def runWarmups (K : Nat) (a : Bool) (r0 : Nat) (u : List Bool) : List Nat → Nat → Option Nat
  | [], S => some S
  | W :: Ws, S =>
    if subMask (fIterN K a r0 S) W && subMask (fimage K a W) W then
      runWarmups K a r0 u Ws (fApplyWord K u W)
    else
      none

/-- Full kernel-decidable check for an `FParamCert`. -/
def FParamCert.check (c : FParamCert) : Bool :=
  decide (1 ≤ c.K) && decide (1 ≤ c.r0) &&
    match runWarmups c.K c.a c.r0 c.u c.warmups (fullSet c.K) with
    | none => false
    | some Sinv =>
      subMask (fIterN c.K c.a c.r0 Sinv) c.wInv &&
      subMask (fimage c.K c.a c.wInv) c.wInv &&
      subMask (fApplyWord c.K c.u c.wInv) Sinv &&
      (if c.a then true else checkWhiteSteps c.K c.r0 Sinv && constBit0 c.K c.wInv) &&
      checkWordConst c.K c.u c.wInv

theorem encAt_runWarmups {x : Int → Bool} {K : Nat} {j : Int} (a : Bool) (r0 : Nat) (u : List Bool)
    {r : Nat} (hr : r0 ≤ r) :
    ∀ (Ws : List Nat) (t r_st S Sinv : Nat),
      runWarmups K a r0 u Ws S = some Sinv →
      EncAt x K t j r_st → S.testBit r_st = true →
      (∀ m s, m < Ws.length → s < r + u.length →
        evol x (t + m * (r + u.length) + s) j = (List.replicate r a ++ u).getD s false) →
      ∃ r', EncAt x K (t + Ws.length * (r + u.length)) j r' ∧ Sinv.testBit r' = true
  | [], t, r_st, S, Sinv, hrun, he, hS, _ => by
    unfold runWarmups at hrun
    injection hrun with hEq
    subst hEq
    exact ⟨r_st, by simpa using he, hS⟩
  | W :: Ws, t, r_st, S, Sinv, hrun, he, hS, hdrv => by
    unfold runWarmups at hrun
    split at hrun
    · rename_i hcond
      rw [Bool.and_eq_true] at hcond
      obtain ⟨rW, heW, hW⟩ := encAt_ge_run a r0 S W hcond.1 hcond.2 hr he hS (fun s hs => by
        have h0 := hdrv 0 s (by simp) (by omega)
        rw [Nat.zero_mul, Nat.add_zero] at h0
        rw [h0, getD_replicate_append_left a u r s hs])
      obtain ⟨rU, heU, hU⟩ := encAt_fApplyWord u (t + r) rW W heW hW (fun s hs => by
        have h0 := hdrv 0 (r + s) (by simp) (by omega)
        rw [Nat.zero_mul, Nat.add_zero] at h0
        rw [show t + r + s = t + (r + s) by omega, h0, getD_replicate_append_right a u r s])
      obtain ⟨r', he', hS'⟩ := encAt_runWarmups a r0 u hr Ws (t + (r + u.length)) rU
        (fApplyWord K u W) Sinv hrun (by rwa [Nat.add_assoc] at heU) hU (fun m s hm hs => by
          have := hdrv (m + 1) s (by simp; omega) hs
          rw [show t + (r + u.length) + m * (r + u.length) + s =
            t + (m + 1) * (r + u.length) + s by rw [Nat.succ_mul]; omega]
          exact this)
      refine ⟨r', ?_, hS'⟩
      rw [show t + (W :: Ws).length * (r + u.length) =
        t + (r + u.length) + Ws.length * (r + u.length) by simp [Nat.succ_mul]; omega]
      exact he'
    · cases hrun

theorem encAt_inv_period {x : Int → Bool} {K : Nat} {j : Int} (a : Bool) (r0 : Nat) (u : List Bool)
    (Sinv Winv : Nat)
    (hentry : subMask (fIterN K a r0 Sinv) Winv = true)
    (hclosed : subMask (fimage K a Winv) Winv = true)
    (hret : subMask (fApplyWord K u Winv) Sinv = true)
    {r : Nat} (hr : r0 ≤ r) :
    ∀ (m t r_st : Nat), EncAt x K t j r_st → Sinv.testBit r_st = true →
      (∀ q s, q < m → s < r + u.length →
        evol x (t + q * (r + u.length) + s) j = (List.replicate r a ++ u).getD s false) →
      ∃ r', EncAt x K (t + m * (r + u.length)) j r' ∧ Sinv.testBit r' = true
  | 0, t, r_st, he, hS, _ => ⟨r_st, by simpa using he, hS⟩
  | m + 1, t, r_st, he, hS, hdrv => by
    obtain ⟨rW, heW, hW⟩ := encAt_ge_run a r0 Sinv Winv hentry hclosed hr he hS (fun s hs => by
      have h0 := hdrv 0 s (by omega) (by omega)
      rw [Nat.zero_mul, Nat.add_zero] at h0
      rw [h0, getD_replicate_append_left a u r s hs])
    obtain ⟨rU, heU, hU⟩ := encAt_fApplyWord u (t + r) rW Winv heW hW (fun s hs => by
      have h0 := hdrv 0 (r + s) (by omega) (by omega)
      rw [Nat.zero_mul, Nat.add_zero] at h0
      rw [show t + r + s = t + (r + s) by omega, h0, getD_replicate_append_right a u r s])
    have hS1 : Sinv.testBit rU = true := subMask_mem hret hU
    obtain ⟨r', he', hS'⟩ := encAt_inv_period a r0 u Sinv Winv hentry hclosed hret hr m
      (t + (r + u.length)) rU (by rwa [Nat.add_assoc] at heU) hS1 (fun q s hq hs => by
        have := hdrv (q + 1) s (by omega) hs
        rw [show t + (r + u.length) + q * (r + u.length) + s =
          t + (q + 1) * (r + u.length) + s by rw [Nat.succ_mul]; omega]
        exact this)
    refine ⟨r', ?_, hS'⟩
    rw [show t + (m + 1) * (r + u.length) = t + (r + u.length) + m * (r + u.length) by
      rw [Nat.succ_mul]; omega]
    exact he'

/-- **Soundness of `FParamCert` for every configuration with a leftmost black cell and any column `j`.** -/
theorem not_eventually_fParam_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (c : FParamCert) (hcheck : c.check = true) :
    ∀ r, c.r0 ≤ r → ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) := by
  unfold FParamCert.check at hcheck
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcheck
  have hK : 1 ≤ c.K := of_decide_eq_true hcheck.1.1
  have hr0 : 1 ≤ c.r0 := of_decide_eq_true hcheck.1.2
  cases hrun : runWarmups c.K c.a c.r0 c.u c.warmups (fullSet c.K) with
  | none => rw [hrun] at hcheck; cases hcheck.2
  | some Sinv =>
    rw [hrun] at hcheck
    have hrest := hcheck.2
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hrest
    have hentry : subMask (fIterN c.K c.a c.r0 Sinv) c.wInv = true := hrest.1.1.1.1
    have hclosed : subMask (fimage c.K c.a c.wInv) c.wInv = true := hrest.1.1.1.2
    have hret : subMask (fApplyWord c.K c.u c.wInv) Sinv = true := hrest.1.1.2
    have hwhiteA := hrest.1.2
    have hwhiteU : checkWordConst c.K c.u c.wInv = true := hrest.2
    intro r hr ⟨T, hT⟩
    let w := List.replicate r c.a ++ c.u
    have hwlen : w.length = r + c.u.length := by simp [w]
    have hwpos : 0 < w.length := by omega
    have hcper : ∀ t, T ≤ t → evol x (t + w.length) j = evol x t j := by
      intro t ht
      rw [hT t ht, hT (t + w.length) (by omega),
        show t + w.length - T = (t - T) + w.length by omega, Nat.add_mod_right]
    have hdrv : ∀ t0, T ≤ t0 → (t0 - T) % w.length = 0 →
        ∀ q s, s < r + c.u.length →
          evol x (t0 + q * (r + c.u.length) + s) j = w.getD s false := by
      intro t0 ht0 hmod0 q s hs
      rw [hT _ (by omega), hwlen]
      have hsub : t0 + q * (r + c.u.length) + s - T = (t0 - T) + s + q * (r + c.u.length) := by omega
      rw [hsub, Nat.add_mul_mod_self_right]
      have hmod' : (t0 - T) % (r + c.u.length) = 0 := by rwa [hwlen] at hmod0
      rw [Nat.add_mod, hmod', Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]
    -- Start at T with encRowAt in fullSet K
    have he0 : EncAt x c.K T j (encRowAt x T j c.K) := encAt_encRowAt x c.K T j
    have hfull0 : (fullSet c.K).testBit (encRowAt x T j c.K) = true := by
      rw [testBit_fullSet]; exact decide_eq_true he0.1
    obtain ⟨r_inv, he_inv, hS_inv⟩ := encAt_runWarmups c.a c.r0 c.u hr c.warmups T _ (fullSet c.K) Sinv
      hrun he0 hfull0 (fun m s _ hs => hdrv T (Nat.le_refl T) (by simp) m s hs)
    let T1 := T + c.warmups.length * (r + c.u.length)
    -- At every phase s < w.length, construct the forced orCol bit f(s)
    have hphase : ∀ s, s < r + c.u.length →
        ∃ b : Bool, ∀ m, orCol x j (T1 + m * (r + c.u.length) + s) = b := by
      intro s hs
      by_cases hws : w.getD s false = true
      · refine ⟨true, fun m => ?_⟩
        unfold orCol
        have hev := hdrv T1 (by omega) (by rw [hwlen]; simp [T1]) m s hs
        rw [hev, hws]; rfl
      · have hwf : w.getD s false = false := by cases h : w.getD s false <;> simp_all
        -- Strip at start of period m lies in Sinv
        have hAtM : ∀ m, ∃ r_m, EncAt x c.K (T1 + m * (r + c.u.length)) j r_m ∧ Sinv.testBit r_m = true := by
          intro m
          exact encAt_inv_period c.a c.r0 c.u Sinv c.wInv hentry hclosed hret hr m T1 r_inv he_inv hS_inv
            (fun q s' _ hs' => hdrv T1 (by omega) (by rw [hwlen]; simp [T1]) q s' hs')
        by_cases hsr : s < r
        · -- White cell inside the a^r run -> c.a must be false
          have ha_false : c.a = false := by
            have := getD_replicate_append_left c.a c.u r s hsr
            change w.getD s false = c.a at this
            rw [hwf] at this; exact this.symm
          have hwhiteA' : checkWhiteSteps c.K c.r0 Sinv = true ∧ constBit0 c.K c.wInv = true := by
            rw [ha_false] at hwhiteA
            simpa [Bool.and_eq_true] using hwhiteA
          by_cases hsr0 : s < c.r0
          · obtain ⟨b, hb⟩ := constBit0_exists c.K (fIterN c.K false s Sinv)
              (checkWhiteSteps_ok c.K c.r0 Sinv s hwhiteA'.1 hsr0)
            refine ⟨b, fun m => ?_⟩
            obtain ⟨r_m, he_m, hS_m⟩ := hAtM m
            obtain ⟨r_s, he_s, hS_s⟩ := encAt_fIterN false s (T1 + m * (r + c.u.length)) r_m Sinv he_m hS_m
              (fun i hi => by
                have := hdrv T1 (by omega) (by rw [hwlen]; simp [T1]) m i (by omega)
                rw [this, getD_replicate_append_left c.a c.u r i (by omega), ha_false])
            unfold orCol
            have hev := hdrv T1 (by omega) (by rw [hwlen]; simp [T1]) m s hs
            rw [hev, hwf, Bool.false_or]
            have hcol1 := he_s.2 0 (by omega)
            rw [hb r_s he_s.1 hS_s] at hcol1
            simpa using hcol1.symm
          · obtain ⟨b, hb⟩ := constBit0_exists c.K c.wInv hwhiteA'.2
            refine ⟨b, fun m => ?_⟩
            obtain ⟨r_m, he_m, hS_m⟩ := hAtM m
            have hentry' : subMask (fIterN c.K false c.r0 Sinv) c.wInv = true := by rwa [ha_false] at hentry
            have hclosed' : subMask (fimage c.K false c.wInv) c.wInv = true := by rwa [ha_false] at hclosed
            obtain ⟨r_s, he_s, hW_s⟩ := encAt_ge_run false c.r0 Sinv c.wInv hentry' hclosed' (by omega : c.r0 ≤ s)
              he_m hS_m (fun i hi => by
                have := hdrv T1 (by omega) (by rw [hwlen]; simp [T1]) m i (by omega)
                rw [this, getD_replicate_append_left c.a c.u r i (by omega), ha_false])
            unfold orCol
            have hev := hdrv T1 (by omega) (by rw [hwlen]; simp [T1]) m s hs
            rw [hev, hwf, Bool.false_or]
            have hcol1 := he_s.2 0 (by omega)
            rw [hb r_s he_s.1 hW_s] at hcol1
            simpa using hcol1.symm
        · -- White cell inside u at index i = s - r
          let i := s - r
          have hi : i < c.u.length := by omega
          have hui : c.u.getD i false = false := by
            have := getD_replicate_append_right c.a c.u r i
            rw [show r + i = s by omega] at this
            change w.getD s false = c.u.getD i false at this
            rw [hwf] at this; exact this.symm
          obtain ⟨b, hb⟩ := constBit0_exists c.K (fApplyWord c.K (c.u.take i) c.wInv)
            (checkWordConst_ok c.K c.u c.wInv i hwhiteU hi hui)
          refine ⟨b, fun m => ?_⟩
          obtain ⟨r_m, he_m, hS_m⟩ := hAtM m
          obtain ⟨rW, heW, hW⟩ := encAt_ge_run c.a c.r0 Sinv c.wInv hentry hclosed hr he_m hS_m (fun k hk => by
            have := hdrv T1 (by omega) (by rw [hwlen]; simp [T1]) m k (by omega)
            rw [this, getD_replicate_append_left c.a c.u r k hk])
          obtain ⟨r_s, he_s, hU_s⟩ := encAt_fApplyWord (c.u.take i) (T1 + m * (r + c.u.length) + r) rW c.wInv
            heW hW (fun k hk => by
              have hkl : k < i := by rw [List.length_take] at hk; omega
              have := hdrv T1 (by omega) (by rw [hwlen]; simp [T1]) m (r + k) (by omega)
              rw [show T1 + m * (r + c.u.length) + r + k = T1 + m * (r + c.u.length) + (r + k) by omega,
                this, getD_replicate_append_right c.a c.u r k, getD_take c.u i k hkl])
          have hlen_take : (c.u.take i).length = i := by rw [List.length_take]; omega
          rw [hlen_take, show T1 + m * (r + c.u.length) + r + i = T1 + m * (r + c.u.length) + s by omega] at he_s
          unfold orCol
          have hev := hdrv T1 (by omega) (by rw [hwlen]; simp [T1]) m s hs
          rw [hev, hwf, Bool.false_or]
          have hcol1 := he_s.2 0 (by omega)
          rw [hb r_s he_s.1 hU_s] at hcol1
          simpa using hcol1.symm
    -- Now orCol x j is eventually periodic with period w.length from T1 on!
    refine Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero j ⟨T, w.length, hwpos, hcper⟩
      ⟨T1, w.length, hwpos, fun t ht => ?_⟩
    have hd := Nat.div_add_mod (t - T1) (r + c.u.length)
    have hlt : (t - T1) % (r + c.u.length) < r + c.u.length := Nat.mod_lt _ (by omega)
    obtain ⟨b, hb⟩ := hphase ((t - T1) % (r + c.u.length)) hlt
    have ht1 : t = T1 + ((t - T1) / (r + c.u.length)) * (r + c.u.length) + (t - T1) % (r + c.u.length) := by
      rw [Nat.mul_comm] at hd; omega
    have ht2 : t + w.length = T1 + ((t - T1) / (r + c.u.length) + 1) * (r + c.u.length) + (t - T1) % (r + c.u.length) := by
      rw [hwlen, Nat.succ_mul]; omega
    rw [ht2, hb _, ht1, hb _]

/-- **Every nonzero finite configuration**: `FParamCert` excludes `a^r ++ u` for all `r ≥ r0`. -/
theorem not_eventually_fParam_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (c : FParamCert) (hcheck : c.check = true) :
    ∀ r, c.r0 ≤ r → ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne
  exact not_eventually_fParam_leftmost hlo hzero j c hcheck

/-- **Single-seed center column**: `FParamCert` excludes `a^r ++ u` for all `r ≥ r0`. -/
theorem not_eventually_fParam (c : FParamCert) (hcheck : c.check = true) :
    ∀ r, c.r0 ≤ r → ¬ EventuallyWord (List.replicate r c.a ++ c.u) := by
  intro r hr hew
  have hlo : seed0 0 = true := rfl
  have hzero : ∀ p, p < 0 → seed0 p = false := fun p hp => by
    unfold seed0; simp [show p ≠ 0 by omega]
  exact not_eventually_fParam_leftmost hlo hzero 0 c hcheck r hr
    ((eventuallyWordAt_seed0_iff _).2 hew)

/-! ### Part 2: General Bit-Parallel Stratified Rank Certificates (`StratifiedCert`) -/

/-- A bit-parallel stratified rank certificate for a single repeating word `w`.
Each level `(isHold, mask)` in `levels` either strictly drops rank in one period (`isHold = false`)
or stays at or below its rank while forcing constant `col 1` at every white phase (`isHold = true`). -/
structure StratifiedCert where
  w : List Bool
  K : Nat
  k : Nat
  levels : List (Bool × Nat)

/-- Cumulative bitmask `R_0 ||| ... ||| R_{h-1}` of the first `h` levels. -/
def cumMask : List (Bool × Nat) → Nat
  | [] => 0
  | (_, m) :: rest => m ||| cumMask rest

/-- Check all stratified levels bottom-up, accumulating `cum`. -/
def checkLevels (K : Nat) (w : List Bool) : Nat → List (Bool × Nat) → Bool
  | _, [] => true
  | cum, (isHold, mask) :: rest =>
    let post := fApplyWord K w mask
    let ok :=
      if isHold then
        subMask post (cum ||| mask) && checkWordConst K w mask
      else
        subMask post cum
    ok && checkLevels K w (cum ||| mask) rest

/-- Full kernel-decidable check for a `StratifiedCert`. -/
def StratifiedCert.check (c : StratifiedCert) : Bool :=
  decide (1 ≤ c.K) && decide (0 < c.w.length) &&
    subMask (fIterW c.K c.w c.k (fullSet c.K)) (cumMask c.levels) &&
    checkLevels c.K c.w 0 c.levels

/-- Exact membership in a list of levels at index `h`. -/
def levelMem (levels : List (Bool × Nat)) (h r : Nat) : Prop :=
  ∃ isHold mask, levels[h]? = some (isHold, mask) ∧ mask.testBit r = true

theorem cumMask_or_eq (acc : Nat) : ∀ (lvls : List (Bool × Nat)),
    ∀ r, (acc ||| cumMask lvls).testBit r = true →
      acc.testBit r = true ∨ ∃ h, h < lvls.length ∧ levelMem lvls h r
  | [], r, h => Or.inl (by simpa [cumMask] using h)
  | (isHold, mask) :: rest, r, h => by
    unfold cumMask at h
    rw [Nat.testBit_or, Nat.testBit_or] at h
    cases ha : acc.testBit r with
    | true => exact Or.inl rfl
    | false =>
      rw [ha, Bool.false_or] at h
      cases hm : mask.testBit r with
      | true => exact Or.inr ⟨0, by simp, isHold, mask, rfl, hm⟩
      | false =>
        rw [hm, Bool.false_or] at h
        have h' : (0 ||| cumMask rest).testBit r = true := by simpa using h
        rcases cumMask_or_eq 0 rest r h' with h0 | ⟨hidx, hlt, ih, m, hget, hbit⟩
        · simp at h0
        · exact Or.inr ⟨hidx + 1, by simp; omega, ih, m, hget, hbit⟩

theorem checkLevels_step (K : Nat) (w : List Bool) :
    ∀ (lvls : List (Bool × Nat)) (acc h : Nat) (isHold : Bool) (mask : Nat),
      checkLevels K w acc lvls = true →
      lvls[h]? = some (isHold, mask) →
      (if isHold then
        subMask (fApplyWord K w mask) (acc ||| cumMask (lvls.take h) ||| mask) = true ∧
        checkWordConst K w mask = true
       else
        subMask (fApplyWord K w mask) (acc ||| cumMask (lvls.take h)) = true)
  | [], _, _, _, _, _, hget => by simp at hget
  | (ih0, m0) :: rest, acc, 0, isHold, mask, hchk, hget => by
    simp at hget
    rcases hget with ⟨rfl, rfl⟩
    unfold checkLevels at hchk
    rw [Bool.and_eq_true] at hchk
    cases ih0
    · simpa [cumMask] using hchk.1
    · simpa [cumMask, Bool.and_eq_true] using hchk.1
  | (ih0, m0) :: rest, acc, h + 1, isHold, mask, hchk, hget => by
    unfold checkLevels at hchk
    rw [Bool.and_eq_true] at hchk
    have hih := checkLevels_step K w rest (acc ||| m0) h isHold mask hchk.2 hget
    have heq : (acc ||| m0) ||| cumMask (rest.take h) = acc ||| cumMask (((ih0, m0) :: rest).take (h + 1)) := by
      simp only [List.take_succ_cons, cumMask]
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_or, Bool.or_assoc]
    rwa [heq] at hih

/-- Every nonincreasing sequence of `Nat`s eventually stabilizes. -/
theorem nat_noninc_stabilizes (f : Nat → Nat) (hmono : ∀ n, f (n + 1) ≤ f n) :
    ∃ N, ∀ n, N ≤ n → f n = f N := by
  have hle : ∀ a b, a ≤ b → f b ≤ f a := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans (hmono _) ih
  have hex : ∀ v, (∃ n, f n ≤ v) → ∃ N, ∀ n, N ≤ n → f n = f N := by
    intro v
    induction v with
    | zero =>
      rintro ⟨n0, hn0⟩
      refine ⟨n0, fun n hn => ?_⟩
      have h1 := hle n0 n hn
      omega
    | succ v ih =>
      rintro ⟨n0, hn0⟩
      by_cases hdrop : ∃ n, n0 ≤ n ∧ f n ≤ v
      · obtain ⟨n1, _, hn1⟩ := hdrop
        exact ih ⟨n1, hn1⟩
      · refine ⟨n0, fun n hn => ?_⟩
        have h1 := hle n0 n hn
        have h2 : ¬ f n ≤ v := fun hle' => hdrop ⟨n, hn, hle'⟩
        omega
  exact hex (f 0) ⟨0, Nat.le_refl _⟩

/-- **Soundness of `StratifiedCert` for every configuration with a leftmost black cell and any column `j`.** -/
theorem not_eventually_stratified_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (c : StratifiedCert) (hcheck : c.check = true) :
    ¬ EventuallyWordAt x j c.w := by
  unfold StratifiedCert.check at hcheck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcheck
  have hK : 1 ≤ c.K := of_decide_eq_true hcheck.1.1.1
  have hwpos : 0 < c.w.length := of_decide_eq_true hcheck.1.1.2
  have hcap : subMask (fIterW c.K c.w c.k (fullSet c.K)) (cumMask c.levels) = true := hcheck.1.2
  have hlvls : checkLevels c.K c.w 0 c.levels = true := hcheck.2
  rintro ⟨T, hT⟩
  have hcper : ∀ t, T ≤ t → evol x (t + c.w.length) j = evol x t j := by
    intro t ht
    rw [hT t ht, hT (t + c.w.length) (by omega),
      show t + c.w.length - T = (t - T) + c.w.length by omega, Nat.add_mod_right]
  have hdrv : ∀ m s, s < c.w.length → evol x (T + m * c.w.length + s) j = c.w.getD s false := by
    intro m s hs
    rw [hT _ (by omega),
      show T + m * c.w.length + s - T = s + m * c.w.length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  let T1 := T + c.k * c.w.length
  let strip (m : Nat) : Nat := encRowAt x (T1 + m * c.w.length) j c.K
  have heStrip : ∀ m, EncAt x c.K (T1 + m * c.w.length) j (strip m) :=
    fun m => encAt_encRowAt x c.K (T1 + m * c.w.length) j
  -- Uniqueness of EncAt
  have encAt_eq : ∀ {t r1 r2}, EncAt x c.K t j r1 → EncAt x c.K t j r2 → r1 = r2 := by
    intro t r1 r2 h1 h2
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < c.K
    · rw [h1.2 i hi, h2.2 i hi]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1.1 (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2.1 (Nat.pow_le_pow_right (by omega) (by omega)))]
  -- Strip 0 is in some level
  have h0_mem : ∃ h, h < c.levels.length ∧ levelMem c.levels h (strip 0) := by
    have he0 := encAt_encRowAt x c.K T j
    have hfull : (fullSet c.K).testBit (encRowAt x T j c.K) = true := by
      rw [testBit_fullSet]; exact decide_eq_true he0.1
    obtain ⟨r', he', hS'⟩ := encAt_fIterW c.w c.k T _ (fullSet c.K) he0 hfull (fun m s _ hs => hdrv m s hs)
    have hr'_eq : r' = strip 0 := encAt_eq he' (by simpa [T1] using heStrip 0)
    rw [hr'_eq] at hS'
    have hcum : (0 ||| cumMask c.levels).testBit (strip 0) = true := by
      simpa using subMask_mem hcap hS'
    rcases cumMask_or_eq 0 c.levels (strip 0) hcum with h0 | hmem
    · simp at h0
    · exact hmem
  -- One-period transition from level h
  have hstep_level : ∀ m h, h < c.levels.length → levelMem c.levels h (strip m) →
      ∃ h', h' ≤ h ∧ h' < c.levels.length ∧ levelMem c.levels h' (strip (m + 1)) ∧
        (h' = h → ∃ mask, c.levels[h]? = some (true, mask) ∧ mask.testBit (strip m) = true ∧
          checkWordConst c.K c.w mask = true) := by
    intro m h hlt ⟨isHold, mask, hget, hbit⟩
    obtain ⟨r', he', hpost⟩ := encAt_fApplyWord c.w (T1 + m * c.w.length) (strip m) mask (heStrip m) hbit
      (fun s hs => by
        rw [show T1 + m * c.w.length + s = T + (c.k + m) * c.w.length + s by
          simp [T1, Nat.add_mul]; omega]
        exact hdrv (c.k + m) s hs)
    have hr'_eq : r' = strip (m + 1) := encAt_eq he' (by
      rw [show T1 + m * c.w.length + c.w.length = T1 + (m + 1) * c.w.length by
        rw [Nat.succ_mul]; omega]
      exact heStrip (m + 1))
    rw [hr'_eq] at hpost
    have hspec := checkLevels_step c.K c.w c.levels 0 h isHold mask hlvls hget
    cases isHold with
    | false =>
      have hsub : subMask (fApplyWord c.K c.w mask) (0 ||| cumMask (c.levels.take h)) = true := hspec
      have hmem := subMask_mem hsub hpost
      rcases cumMask_or_eq 0 (c.levels.take h) (strip (m + 1)) hmem with h0 | ⟨h', hh'lt, ih', m', hget', hbit'⟩
      · simp at h0
      · have hh'_lt_h : h' < h := by rw [List.length_take] at hh'lt; omega
        have hget_full : c.levels[h']? = some (ih', m') := by
          rw [List.getElem?_take_of_lt hh'_lt_h] at hget'; exact hget'
        exact ⟨h', by omega, by omega, ⟨ih', m', hget_full, hbit'⟩, fun heq => absurd heq (by omega)⟩
    | true =>
      obtain ⟨hsub, hconst⟩ := hspec
      have hmem := subMask_mem hsub hpost
      rw [Nat.testBit_or] at hmem
      cases hm' : mask.testBit (strip (m + 1)) with
      | true =>
        exact ⟨h, Nat.le_refl h, hlt, ⟨true, mask, hget, hm'⟩, fun _ => ⟨mask, hget, hbit, hconst⟩⟩
      | false =>
        rw [hm', Bool.or_false] at hmem
        rcases cumMask_or_eq 0 (c.levels.take h) (strip (m + 1)) hmem with h0 | ⟨h', hh'lt, ih', m', hget', hbit'⟩
        · simp at h0
        · have hh'_lt_h : h' < h := by rw [List.length_take] at hh'lt; omega
          have hget_full : c.levels[h']? = some (ih', m') := by
            rw [List.getElem?_take_of_lt hh'_lt_h] at hget'; exact hget'
          exact ⟨h', by omega, by omega, ⟨ih', m', hget_full, hbit'⟩, fun heq => absurd heq (by omega)⟩
  -- Build a nonincreasing rank trajectory rk : Nat → Nat
  have htraj : ∃ rk : Nat → Nat, (∀ m, rk m < c.levels.length ∧ levelMem c.levels (rk m) (strip m)) ∧
      (∀ m, rk (m + 1) ≤ rk m) ∧
      (∀ m, rk (m + 1) = rk m → ∃ mask, c.levels[rk m]? = some (true, mask) ∧
        mask.testBit (strip m) = true ∧ checkWordConst c.K c.w mask = true) := by
    let P (m h : Nat) : Prop := h < c.levels.length ∧ levelMem c.levels h (strip m)
    have h0 : ∃ h, P 0 h := h0_mem
    let build : (m : Nat) → { h : Nat // P m h } :=
      Nat.rec ⟨Classical.choose h0, Classical.choose_spec h0⟩ fun m prev =>
        let hnext := hstep_level m prev.1 prev.2.1 prev.2.2
        ⟨Classical.choose hnext, (Classical.choose_spec hnext).2.1, (Classical.choose_spec hnext).2.2.1⟩
    refine ⟨fun m => (build m).1, fun m => (build m).2, fun m => ?_, fun m heq => ?_⟩
    · exact (Classical.choose_spec (hstep_level m (build m).1 (build m).2.1 (build m).2.2)).1
    · exact (Classical.choose_spec (hstep_level m (build m).1 (build m).2.1 (build m).2.2)).2.2.2 heq
  obtain ⟨rk, _, hmono, hhold⟩ := htraj
  obtain ⟨M0, hstab⟩ := nat_noninc_stabilizes rk hmono
  have hM0_eq : rk (M0 + 1) = rk M0 := hstab (M0 + 1) (by omega)
  obtain ⟨mask, hgetM0, _, hconstM0⟩ := hhold M0 hM0_eq
  -- For every m ≥ M0, strip m is in mask!
  have hinMask : ∀ m, M0 ≤ m → mask.testBit (strip m) = true := by
    intro m hm
    have heq1 : rk m = rk M0 := hstab m hm
    have heq2 : rk (m + 1) = rk m := by rw [hstab (m + 1) (by omega), heq1]
    obtain ⟨mask', hget', hbit', _⟩ := hhold m heq2
    rw [heq1, hgetM0] at hget'
    injection hget' with hp
    have : mask = mask' := congrArg Prod.snd hp
    rwa [this]
  let T2 := T1 + M0 * c.w.length
  -- At every phase s < w.length, orCol x j is constant across all periods m ≥ M0
  have hphase : ∀ s, s < c.w.length →
      ∃ b : Bool, ∀ q, orCol x j (T2 + q * c.w.length + s) = b := by
    intro s hs
    by_cases hws : c.w.getD s false = true
    · refine ⟨true, fun q => ?_⟩
      unfold orCol
      have hev : evol x (T2 + q * c.w.length + s) j = c.w.getD s false := by
        rw [show T2 + q * c.w.length + s = T + (c.k + M0 + q) * c.w.length + s by
          simp [T2, T1, Nat.add_mul]; omega]
        exact hdrv (c.k + M0 + q) s hs
      rw [hev, hws]; rfl
    · have hwf : c.w.getD s false = false := by cases h : c.w.getD s false <;> simp_all
      obtain ⟨b, hb⟩ := constBit0_exists c.K (fApplyWord c.K (c.w.take s) mask)
        (checkWordConst_ok c.K c.w mask s hconstM0 hs hwf)
      refine ⟨b, fun q => ?_⟩
      have hmq : M0 ≤ M0 + q := by omega
      have hstart_eq : T1 + (M0 + q) * c.w.length = T2 + q * c.w.length := by
        simp [T2, Nat.add_mul]; omega
      obtain ⟨r_s, he_s, hU_s⟩ := encAt_fApplyWord (c.w.take s) (T1 + (M0 + q) * c.w.length)
        (strip (M0 + q)) mask (heStrip (M0 + q)) (hinMask (M0 + q) hmq) (fun i hi => by
          have hil : i < s := by rw [List.length_take] at hi; omega
          rw [show T1 + (M0 + q) * c.w.length + i = T + (c.k + M0 + q) * c.w.length + i by
            simp [T1, Nat.add_mul]; omega]
          rw [hdrv (c.k + M0 + q) i (by omega), getD_take c.w s i hil])
      have hlen_take : (c.w.take s).length = s := by rw [List.length_take]; omega
      rw [hlen_take, hstart_eq] at he_s
      unfold orCol
      have hev : evol x (T2 + q * c.w.length + s) j = c.w.getD s false := by
        rw [show T2 + q * c.w.length + s = T + (c.k + M0 + q) * c.w.length + s by
          simp [T2, T1, Nat.add_mul]; omega]
        exact hdrv (c.k + M0 + q) s hs
      rw [hev, hwf, Bool.false_or]
      have hcol1 := he_s.2 0 (by omega)
      rw [hb r_s he_s.1 hU_s] at hcol1
      simpa using hcol1.symm
  refine Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero j ⟨T, c.w.length, hwpos, hcper⟩
    ⟨T2, c.w.length, hwpos, fun t ht => ?_⟩
  have hd := Nat.div_add_mod (t - T2) c.w.length
  have hlt : (t - T2) % c.w.length < c.w.length := Nat.mod_lt _ hwpos
  obtain ⟨b, hb⟩ := hphase ((t - T2) % c.w.length) hlt
  have ht1 : t = T2 + ((t - T2) / c.w.length) * c.w.length + (t - T2) % c.w.length := by
    rw [Nat.mul_comm] at hd; omega
  have ht2 : t + c.w.length = T2 + ((t - T2) / c.w.length + 1) * c.w.length + (t - T2) % c.w.length := by
    rw [Nat.succ_mul]; omega
  rw [ht2, hb _, ht1, hb _]

/-- **Every nonzero finite configuration**: `StratifiedCert` excludes `c.w`. -/
theorem not_eventually_stratified_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (c : StratifiedCert) (hcheck : c.check = true) :
    ¬ EventuallyWordAt x j c.w := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne
  exact not_eventually_stratified_leftmost hlo hzero j c hcheck

/-- **Single-seed center column**: `StratifiedCert` excludes `c.w`. -/
theorem not_eventually_stratified (c : StratifiedCert) (hcheck : c.check = true) :
    ¬ EventuallyWord c.w := by
  intro hew
  have hlo : seed0 0 = true := rfl
  have hzero : ∀ p, p < 0 → seed0 p = false := fun p hp => by
    unfold seed0; simp [show p ≠ 0 by omega]
  exact not_eventually_stratified_leftmost hlo hzero 0 c hcheck
    ((eventuallyWordAt_seed0_iff _).2 hew)

/-! ### Part 3: 22 Sharpened Infinite White-Padded Families (`0^r u`, `|u| ≤ 6`) -/

def whiteParamTable : List FParamCert := [
  { a := false, r0 := 9, u := [true, false, true], K := 10, warmups := [0x20683028a120202820290022a020222aa828a02920200022202900228028202b0060202a802020292008802220200222a828a0212020102220280062a028202920281020a120202820280022a0202029802020290020002220290022202802220060202a802020292008802221200222a828a0202020102220280062a0282029, 0x20282028a020202820280022a020202a2028a02820200022202800228020202a0020202a8020202820088022202000222028a0202020002220280022a020202820280020a020202820280022a0202028002020280020002220280022202000220020202a8020202820088022202000222028a0202020002220280022a0202028, 0x2028202820202028202800202020202820282028202000202028002000202028002020280020202820080020202000202028202020200020202800202020202820280020202020282028002020202028002020280020002020280020202000200020202800202028200800202020002020282020202000202028002020202028], wInv := 0x2028202820202028202800202020202820282020202000202028002000202028002020280020202820080020202000202028202020200020202800202020202820280020202020282028002020202028002020200020002020280020202000200020202800202028200800202020002020282020202000202028002020202028 },
  { a := false, r0 := 17, u := [true, false, false, true], K := 8, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a0282221, 0x2020000000202000202000200020202020200000002000000020002000202020, 0x2020000000202000202000000020202020200000002000000020000000202020], wInv := 0x2020000000202000202000000020202020200000002000000020000000202020 },
  { a := false, r0 := 9, u := [true, true, false, true], K := 12, warmups := [0x202820282120202020210022a020202aa828202920200022202800208020200a0060202a002020212008802220200022282020202020002220280060a020202820281020a020202820280022a0202029802020200020002220280022202802220060202a802020292008802220200222a808a0002020102020280022a0202029200020082120002020280022a020222aa808a00820200020202000228020202b002000228000202820088002202000208020202000200022202800600028002020281020a020202820280002a0202029802020280020002020290022202802220060202a802020282008802221200222a828a02020201022202800228020202100202028802020082009002220200022a8282021202000222028002080282008006020280020202020080022202002222828a02020200022202800228020202920080000202000202020002280202009800020080020002020280022202002220020002280202029200880002020002080202020002010222028006020200020200020082120002020280022a0202228a808a008202000202020002280202023002000228000202820088002202000208020202100200022202800600028002020201020a020202820280002a0200028802020280020002020290020202802220060202a002020282008802221200222a828a0202020102220280022a0202021, 0x202820282020202020200022a0202028a028202020200020202800208020200800202022002020202008802220200020202020202020002020280020002020282028002020202028202800222020202880202020002000202008002220200022002020220020202820088022202000202000a00020200020002800202020202820002008202000202028002280202028a008a0002020002020200020802020280020002200002028200880022020002000202020002000202008002000200020202000202020202820280002a020202800202020002000202008002220200022002020220020202820088022202000202020a0202020002020280020002020200020202800202008200800222020002020282020202000202028002080202008002020200020202020080022202000202020a0202020002020280020002020282008000020200020002000228020200880002000002000202008002220200022002000220020202820088000202000200020202000200020202800202020002020002008202000202028002280202028a008a0002020002020200020802020200020002200002028200880022020002000202020002000202008002000200020202000202020202820280002a020002800202020002000202008002020200022002020220020202820088022202000202020a020202000202028002020202020, 0x202820282020202020200022202020282028202020200020202800200020200800202020002020202008802220200020202020202020002020280020002020282028002020202028202800222020202800202020002000202008002220200020002020200020202820088022202000202000a000202000200028002020202028200020082020002020280022002020282008a00020200020202000200020202800200020000020282008800220200020002020200020002020080020002000202020002020202028202800022020202800202020002000202008002220200020002020200020202820088022202000202020a0202020002020280020002020200020202800202008200800222020002020282020202000202028002000202008002020200020202020080022202000202020a02020200020202800200020202820080000202000200020002000202008000020000020002020080022202000200020002000202028200880002020002000202020002000202028002020200020200020082020002020280022002020282008a00020200020202000200020202000200020000020282008800220200020002020200020002020080020002000202020002020202028202800022020002800202020002000202008002020200020002020200020202820088022202000202020a020202000202028002020202020, 0x2028202820202020202000202020202820282020202000202028002000202008002020200020202020080020202000202020202020200020202800200020202820280020202020282028002020202028002020200020002020080020202000200020202000202028200800202020002020002000202000200028002020202028200020082020002020280020002020282008200020200020202000200020202800200020000020282008000020200020002020200020002020080020002000202020002020202028202800002020202800202020002000202008002020200020002020200020202820080020202000202020202020200020202800200020202000202028002020082008002020200020202820202020002020280020002020080020202000202020200800202020002020202020202000202028002000202028200800002020002000200020002020080000200000200020200800202020002000200020002020282008000020200020002020200020002020280020202000202000200820200020202800200020202820082000202000202020002000202020002000200000202820080000202000200020202000200020200800200020002020200020202020282028000020200028002020200020002020080020202000200020202000202028200800202020002020202020202000202028002020202020], wInv := 0x2028202820202020202000202020202820282020202000202028002000202008002020200020202020080020202000202020202020200020202800200020202820280020202020282028002020202028002020200020002020080020202000200020202000202028200800202020002020002000202000200028002020202028200020082020002020280020002020282008200020200020202000200020202800200020000020282008000020200020002020200020002020080020002000202020002020202028202800002020202800202020002000202008002020200020002020200020202820080020202000202020202020200020202800200020202000202028002020082008002020200020202820202020002020280020002020080020202000202020200800202020002020202020202000202028002000202028200800002020002000200020002020080000200000200020200800202020002000200020002020282008000020200020002020200020002020280020202000202000200820200020202800200020202820082000202000202020002000202020002000200000202820080000202000200020202000200020200800200020002020200020202020282028000020200028002020200020002020080020202000200020202000202028200800202020002020202020202000202028002020202020 },
  { a := false, r0 := 12, u := [true, false, false, false, true], K := 11, warmups := [0x20203028a120202020210020a020202028202029202000222028002000282000006020280020202120000020202002202820202100200022202000602020202120201020a020202020200020a0202021002020280020002220280020202802200060202a80202021200000202120022028202020002010222020006020202021200020082120002020210020a020222028002008202000202020002000202001002000208020202120000000202000200020202100200022202000602028002020201020a02020202020000020200021002020280020002220290020202802200060202a80202020200000202120022028202020002010222020006020202021, 0x2020202820202020202000202020202020202028202000222028002000202000002020280020202020000020202000202020202000200022202000200020202020200020202020202020000020202020002020280020002220280020002000200020202a002020202000002020200020202020200020002220200020202020202000200820200020202000200020202020002008202000202020002000202000002000200020202020000000202000200020202000200022202000200020002020200020202020202020000020200020002020280020002220280020002000200020202a00202020200000202020002020202020002000222020002020202020, 0x20202020202020202020002020202020202020202020002020200020002020000020202000202020200000202020002020202020002000202020002000202020202000202020202020200000202020200020202000200020200000200020002000202020002020202000002020200020202020200020002020200020202020202000200020200020202000200020202020002000202000202020002000202000002000200000202020000000202000200020202000200020200000200020002020200020202020202020000020200020002020200020002020000020002000200020202000202020200000202020002020202020002000202020002020202020, 0x20202000002020202020002000202020202020000020002020200020002020000020202000202000200000200020002020202000002000202020000000202020202000000020202020200000002020200020200000200020200000200020002000202000002020002000002000200020202020000020002000200020002020202000200000200020202000200020202020002000002000202020002000202000002000200000200020000000002000200020200000200020200000200020002020200000002020202020000000200020002020000020002020000020002000200020202000202000200000200020002020202000002000200020002000202020, 0x20200000002020002020002000202020202000000020000000200020002020000020000000202000000000200020002020200000002000000020000000202020202000000020200020200000002020200020000000200000000000200020002000200000002020002000002000200020202000000020000000200020002020202000000000200000002000200020202020000000002000000020002000202000002000000000200020000000002000200020000000200000000000200020002020200000002020002020000000200020002000000020000000000020002000200020000000202000200000200020002020200000002000000020002000202020, 0x200000002000000020000000200000002000000020000000200000002000000020000000200000000000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000000000000020000000200000002000000000000000200000002000000020000000200000002000000000000000200000002000000020000000000000002000000020000000200000002000000000000000000000002000000020000000200000000000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000000000000020000000200000002000000020000000200000], wInv := 0x200000002000000020000000200000002000000020000000200000002000000020000000200000000000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000000000000020000000200000002000000000000000200000002000000020000000200000002000000000000000200000002000000020000000000000002000000020000000200000002000000000000000000000002000000020000000200000000000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000000000000020000000200000002000000020000000200000 },
  { a := false, r0 := 8, u := [true, false, false, true, true], K := 9, warmups := [0x2868b02aa120222820290222a120222ba828a02b2020022220290262a028222b0060302a802022292009802221200222a828a0232020102220280262a028222b, 0x2028202a20202028202800222020202a2028202a20200022202800222020202a0020202a0020202820080022202000222028202220200022202800222020202a, 0x2028202a2020202820280022202020282028202a2020002020280022202020280020202800202028200800222020002020282022202000202028002220202028, 0x20282028202020282028002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028], wInv := 0x20282028202020282028002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028 },
  { a := false, r0 := 18, u := [true, true, false, false, true], K := 10, warmups := [0x20603008a12020002021002080202220282020092020002220290020002820010060200a8020200120000020002002202820200100201022202800600028202120201000a12020202020000080202021002020090020002200290020002802200060200a80202001200000200120022028202000002010222020006000282021, 0x2020000000202000202000000020202020200000002000000020000000202000002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020], wInv := 0x2020000000202000202000000020202020200000002000000020000000202000002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020 },
  { a := false, r0 := 10, u := [true, true, true, false, true], K := 9, warmups := [0x28683028a120202820290022a120222b282820292020002220290062a02822230060302a802020292009002221200222282820212020102220280062a0282221, 0x2028202820202028202800222020202a202820282020002020280022202020220020202a00202028200800222020002220282020202000202028002220202020, 0x20202020002020202020002000202020202020000020002020200020002020200020202000202020200000200020002020202000002000202020002000202020], wInv := 0x20202020002020202020002000202020202020000020002020200020002020200020202000202020200000200020002020202000002000202020002000202020 },
  { a := false, r0 := 15, u := [true, true, true, true, true], K := 10, warmups := [0x20603008a12020202021002080202220282020092020002220290020002820010060200a8020200120000020002002202820200100201022202800600028202120201000a12020202020000080202021002020090020002200290020002802200060200a80202001200000200120022028202000002010222020006000282021, 0x2020200000202000202000200020202020200000002000000020002000202000002020000020200020000020002000202020200000200000002000200020202020200000002020002020000000202020002020000020000000000020002000200020200000202000200000200020002020202000002000000020002000202020, 0x2020000000202000202000200020202020200000002000000020002000202000002000000020200020000020002000202020000000200000002000200020202020200000002020002020000000202020002000000020000000000020002000200020000000202000200000200020002020200000002000000020002000202020, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000], wInv := 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000 },
  { a := false, r0 := 17, u := [true, false, false, false, false, true], K := 11, warmups := [0x20203008a1202000202100208020202028200009002000022028002000282000006020080020200100000020002002202820200100200022002000400020202120201000a02020202020000080202021002000080020000200280020002802200060200a802020012000002001200220282020000020102200200060002020212000200821200000202100208020222028000008002000002020002000202001002000008000200120000000002000200020200100200022002000600028002020201000a02020202020000000200021002000080020000200290020002802200060200a80202000200000200120022028200000002010220020006000202021, 0x20200000002020002020002000202020202000000020000000200020002020000020000000202000000000200020002020200000002000000020000000202020202000000020200020200000002020200020000000200000000000200020002000200000002020002000002000200020202000000020000000200020002020202000000000200000002000200020202020000000002000000020002000202000002000000000200020000000002000200020000000200000000000200020002020200000002020002020000000200020002000000020000000000020002000200020000000202000200000200020002020200000002000000020002000202020, 0x200000002020002020000000202020002000000020000000200000002020000020000000202000000000000020002000200000002000000020000000202020202000000020200020200000002020200020000000200000000000000020002000200000002020002000000000200020002000000020000000200000002020200000000000200000002000000020202000000000002000000020000000202000002000000000200020000000002000200020000000200000000000000020002020200000002020002020000000200020002000000020000000000000002000200020000000202000200000000020002000200000002000000020000000202020], wInv := 0x200000002020002020000000202020002000000020000000200000002020000020000000202000000000000020002000200000002000000020000000202020202000000020200020200000002020200020000000200000000000000020000000200000002020002000000000200020002000000020000000200000002020200000000000200000002000000020200000000000002000000020000000202000002000000000200020000000002000200020000000200000000000000020002020200000002020002020000000200020002000000020000000000000002000000020000000202000200000000020002000200000002000000020000000202000 },
  { a := false, r0 := 14, u := [true, false, false, false, true, true], K := 8, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a0282221, 0x2020200000202000202000200020202020202000002000000020002000202020, 0x2020000000202000202000200020202020200000002000000020002000202020, 0x2020000000202000202000000020202020200000002000000020000000202020], wInv := 0x20000000202000002000000020202000200000002000000020000000202020 },
  { a := false, r0 := 16, u := [true, false, false, true, false, true], K := 8, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a0282221, 0x2020200000202000202000200020202020202000002000000020002000202020, 0x2020000000202000202000000020202020200000002000000020000000202020], wInv := 0x2020000000202000202000000020202020200000002000000020000000202020 },
  { a := false, r0 := 18, u := [true, false, false, true, true, true], K := 8, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a0282221, 0x2020000000202000202000000020202020200000002000000020000000202020], wInv := 0x2020000000202000202000000020202020200000002000000020000000202020 },
  { a := false, r0 := 9, u := [true, false, true, false, false, true], K := 8, warmups := [0xa868b02aa120302920298022a128222ba868a02b2120102220298062a028222b, 0xa028a02aa020202820288022a020202aa028a02a2020002220288022a020202a, 0x2028202a20202028202800222020202a2028202820200022202800222020202a, 0x2028202820202028202800202020202820282028202000202028002020202028], wInv := 0x2028202820202028202800202020202820282028202000202028002020202028 },
  { a := false, r0 := 9, u := [true, false, true, false, true, true], K := 9, warmups := [0x2868b028a120202820290022a120222ba828a0292020002220290062a028222b0060302a802020292009802221200222a828a0212020102220280062a0282229, 0x20282028202020282028002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028], wInv := 0x20202020002020202020002000202020202020000020002020200020002020200020202000202020200000200020002020202000002000202020002000202020 },
  { a := false, r0 := 16, u := [true, false, true, true, false, true], K := 10, warmups := [0x20603008a12020002021002080202220282020092020002220290020002820010060200a8020200120000020002002202820200100201022202800600028202120201000a12020202020000080202021002020090020002200290020002802200060200a80202001200000200120022028202000002010222020006000282021, 0x2020200000202000202000200020202020202000002000000020002000202000002020000020200020000020002000202020200000200000002000200020202020200000002020002020000000202020002020000020000000000020002000200020200000202000200000200020002020202000002000000020002000202020, 0x20000000202000002000000020200000200000002000000020000000202000002000000020200000000000002000000020000000200000002000000020200000200000002020000020000000202000002000000020000000000000002000000020000000202000000000000020000000200000002000000020000000202000], wInv := 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000 },
  { a := false, r0 := 8, u := [true, true, false, false, true, true], K := 9, warmups := [0x2868b02aa120222820290222a120222ba828a02b2020022220290262a028222b0060302a802022292009802221200222a828a0232020102220280262a028222b, 0x2028202a2020202820280022202020282028202a2020002020280022202020280020202800202028200800222020002020282022202000202028002220202028], wInv := 0x20282028202020282028002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028 },
  { a := false, r0 := 17, u := [true, true, false, true, false, true], K := 8, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a0282221, 0x2020000000202000202000200020202020200000002000000020002000202020, 0x20000000200000002000000020000000200000002000000020000000200000], wInv := 0x20000000200000002000000020000000200000002000000020000000200000 },
  { a := false, r0 := 10, u := [true, true, false, true, true, true], K := 10, warmups := [0x20683028a120202820290022a020222a282820292020002220290022002820230060202a8020202920080022202002222828202120201022202800622028202120281020a120202820280022a0202029002020290020002220290022202802220060202a80202029200800222120022228282020202010222020006220282021, 0x20202028202020202020002020202020202820282020002220280022002020200020202a0020202020080020202000202028202020200022202800222020202020280020202020202020002220202020002020280020002220280020202000200020202a00202020200800202020002020282020202000222020002220202020, 0x2020202820202020202000202020202020282028202000202028002000202020002020280020202020080020202000202028202000200020202800202020202020280020202020202020002020202020002020280020002020280020202000200020202800202020200800202020002020282020002000202020002020202020], wInv := 0x2020202020202020202000202020202020202020202000202020002000202020002020200020202020000020202000202020202000200020202000202020202020200020202020202020002020202020002020200020002020200020202000200020202000202020200000202020002020202020002000202020002020202020 },
  { a := false, r0 := 16, u := [true, true, true, false, false, true], K := 8, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a0282221, 0x2020200000202000202000200020202020202000002000000020002000202020, 0x2020000000202000202000000020202020200000002000000020000000202020], wInv := 0x20000000202000002000000020202000200000002000000020000000202020 },
  { a := false, r0 := 18, u := [true, true, true, false, true, true], K := 8, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a0282221, 0x2020000000202000202000000020202020200000002000000020000000202020], wInv := 0x20000000200000002000000020000000000000002000000020000000200000 },
  { a := false, r0 := 23, u := [true, true, true, true, false, true], K := 12, warmups := [0x2020200021202000202100208020202028200001002000022028000000202000006020000020200100000000002000202820200000200020002000400020202000201000002020000020000080200021002000000020000200280020002802000060200280202001200000000020002020000000002010200020002000202021200020002120000020200020802022202800000000200000202000000020200100200000000020000000000000200020002020000020002000000060002800202020100020202020202000000020002100200008002000000009002000280220006020028020200020000000012000202020000000201020002000200020202100202000002020000001002000200020282000010020000220280020002820000060200000202000000000000020002028200000002000000020000000202001200000002020000020200000802000010000000800200000002000000020020000200002802020012000000000200020002000000020102000000060002000202000200021200000202000208020222008000000002000000020000000202001002000000000200000000000002000200020200100200020000000600028002020201000202020202020000000200020002000080020000000090020002802200060200200202000200000000120002020200000002010200020002000202021, 0x20000000200000002000000020000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000000000000000000020000000200000002000000000000000200000002000000000000000200000000000000000000000200000000000000020000000000000002000000020000000200000002000000000000000000000002000000000000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000200000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000000000000020000000200000000000000000000000200000000000000020000000200000000000000000000000200000000000000020000000000000002000000000000000200000002000000020000000000000002000000020000000000000002000000000000000000000002000000000000000200000000000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000200000, 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000000000000000000020000000200000000000000000000000200000002000000000000000200000000000000000000000200000000000000020000000000000002000000020000000200000002000000000000000000000002000000000000000000000000000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000200000000000000020000000200000000000000000000000000000002000000020000000200000000000000020000000200000000000000000000000200000000000000000000000000000000000000000000000200000000000000020000000000000002000000000000000200000002000000000000000000000002000000020000000000000002000000000000000000000002000000000000000200000000000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000], wInv := 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000000000000200000000000000000000000200000000000000020000000000000002000000020000000200000000000000000000000000000002000000000000000000000000000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000200000000000000020000000200000000000000000000000000000002000000020000000200000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000200000000000000020000000000000002000000000000000200000000000000000000000000000002000000020000000000000002000000000000000000000002000000000000000200000000000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000 },
  { a := false, r0 := 15, u := [true, true, true, true, true, true], K := 8, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a0282221, 0x2020000000202000202000200020202020200000002000000020002000202020, 0x20000000202000002000000020202000200000002000000020000000202020], wInv := 0x20000000202000002000000020202000200000002000000020000000202020 }
]

theorem whiteParamTable_ok : whiteParamTable.all FParamCert.check = true := by decide +kernel

/-- **All 22 sharpened infinite white-padded families `0^r u` (`r ≥ r0`) are excluded** in every
column of every nonzero finite configuration (and arbitrary transient). -/
theorem not_eventually_whiteParamTable_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (c : FParamCert) (hc : c ∈ whiteParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) :=
  not_eventually_fParam_finite hfin hne j c (List.all_eq_true.mp whiteParamTable_ok c hc) r hr

/-- **All 22 sharpened infinite white-padded families `0^r u` (`r ≥ r0`) are excluded** for the
single-seed center column. -/
theorem not_eventually_whiteParamTable (c : FParamCert) (hc : c ∈ whiteParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWord (List.replicate r c.a ++ c.u) :=
  not_eventually_fParam c (List.all_eq_true.mp whiteParamTable_ok c hc) r hr

/-! ### Part 4: 19 New/Sharpened Infinite Black-Padded Families (`1^r u`, `|u| ∈ {5, 6}`) -/

def blackParamTable : List FParamCert := [
  { a := true, r0 := 16, u := [false, false, true, false, false], K := 7, warmups := [], wInv := 0x4000440040004440400040004000444 },
  { a := true, r0 := 14, u := [false, false, true, true, false], K := 8, warmups := [0x4400044044040444440004000404044404000440400404044400040004040444, 0x400044044000444040004000400044404000440400004040400040004000444], wInv := 0x400044004000444040004000400044404000440000004040400040004000444 },
  { a := true, r0 := 16, u := [false, true, false, false, false], K := 7, warmups := [], wInv := 0x4000440040004440400040004000444 },
  { a := true, r0 := 9, u := [false, false, false, false, false, false], K := 5, warmups := [], wInv := 0x44444444 },
  { a := true, r0 := 8, u := [false, false, false, false, true, false], K := 6, warmups := [0x4646444646044446], wInv := 0x4444044444040444 },
  { a := true, r0 := 9, u := [false, false, false, true, false, false], K := 5, warmups := [], wInv := 0x44444444 },
  { a := true, r0 := 9, u := [false, false, false, true, true, false], K := 5, warmups := [], wInv := 0x44444444 },
  { a := true, r0 := 16, u := [false, false, true, false, false, false], K := 7, warmups := [], wInv := 0x4000440040004440400040004000444 },
  { a := true, r0 := 8, u := [false, false, true, false, true, false], K := 5, warmups := [0x46464446], wInv := 0x44444444 },
  { a := true, r0 := 14, u := [false, false, true, true, false, false], K := 7, warmups := [0x44000440440404444400040004040444], wInv := 0x4000440040004440400040004000444 },
  { a := true, r0 := 9, u := [false, false, true, true, true, false], K := 5, warmups := [], wInv := 0x44444444 },
  { a := true, r0 := 16, u := [false, true, false, false, false, false], K := 7, warmups := [], wInv := 0x4000440040004440400040004000444 },
  { a := true, r0 := 15, u := [false, true, false, false, true, false], K := 7, warmups := [], wInv := 0x44000440440004444400040004000444 },
  { a := true, r0 := 15, u := [false, true, false, true, false, false], K := 7, warmups := [0x44000440440004444400040004000444], wInv := 0x4000440040004400400040004000440 },
  { a := true, r0 := 9, u := [false, true, false, true, true, false], K := 5, warmups := [], wInv := 0x44444444 },
  { a := true, r0 := 9, u := [false, true, true, false, false, false], K := 5, warmups := [], wInv := 0x44444444 },
  { a := true, r0 := 9, u := [false, true, true, false, true, false], K := 5, warmups := [], wInv := 0x44444444 },
  { a := true, r0 := 15, u := [false, true, true, true, false, false], K := 7, warmups := [], wInv := 0x44000440440004444400040004000444 },
  { a := true, r0 := 15, u := [false, true, true, true, true, false], K := 7, warmups := [], wInv := 0x44000440440004444400040004000444 }
]

theorem blackParamTable_ok : blackParamTable.all FParamCert.check = true := by decide +kernel

/-- **All 19 new/sharpened infinite black-padded families `1^r u` (`r ≥ r0`) are excluded** in every
column of every nonzero finite configuration. -/
theorem not_eventually_blackParamTable_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (c : FParamCert) (hc : c ∈ blackParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) :=
  not_eventually_fParam_finite hfin hne j c (List.all_eq_true.mp blackParamTable_ok c hc) r hr

/-- **All 19 new/sharpened infinite black-padded families `1^r u` (`r ≥ r0`) are excluded** for the
single-seed center column. -/
theorem not_eventually_blackParamTable (c : FParamCert) (hc : c ∈ blackParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWord (List.replicate r c.a ++ c.u) :=
  not_eventually_fParam c (List.all_eq_true.mp blackParamTable_ok c hc) r hr

/-! ### Part 5: 7 Brand-New Open Short-Period Words (Stratified Rank Certificates) -/

def rankCert_00000001 : StratifiedCert :=
  { w := [false, false, false, false, false, false, false, true],
    K := 12,
    k := 8,
    levels := [
    (true, 0x10000000101000000000100000001000100000001000000010001000101000000000000000100000000010001000100010000000100000000000000010101000100000001010000000000000100010001000000010000000000010000000000010000000100000000000100010001000000000001000000000001000001010000000000010000000000010000000100000000000100000000000100010100000100000000010000000000000100010001000000000000000000010001000100010000000101000001000000010001000100000001000000000001000000010001000000010100000000010001000100000000000100000000000100000101000100000001010000000001000000010001000000000000000100010001010000000000000101000000000100000001000100000001000000000000000101000000000000010000000000000001000000000000000100000000000100000000000100000000010000000000000100010000000000010000000000010000000100000000000100000000000100000001000000000001000000000001000101000001000000000100000000000001000100010000000000000000000100010001000100000000010000010000000100010001000000010000000000010000000100010000000101000000000100010001000000000001000000000000000001010),
    (false, 0x1000004010000040000000000000000000000040000000001000000010000000000000000000000000101000000010000000100000000000002000000000000000001000001000400000000000000000100000100000100000000000000000000000000000000040001000000000000010000000000000000010000000000000000000401000000000000000000010001000000000000000000000000000100000400000000000400000100010001000100000000000001000200000000010000000004000100000000000000000000010000010100000000000000000000000004000000000000000001000000000001000000010000000000000000000000000000000100000000000000010000000000000000000000010000000000000000000000010000000000010000000100000001000000010000000000000000000000010000010004000000000000000001000001010000000000000001000000000000000000000401010100000000100100000001000000000000000000000000000000010000040000000000000100010000040000000000000000000001000004000000000004000001000100000001000000000000000002000001000000000000040000000000000000000000000100000001000000000000000000000000000000200000040000010000000000010000000100000),
    (false, 0x1000000000000001010000000000000000000000000000000000000001000004000000000000000000000000001000000001000010000000000000000000000010000000000000010100000000000000000000000000000001000000010000040000000000000000000000020100000010000000000000000000000000000100100000000004000000000000000000000004000000000000000000000001000000000000000000010000000000100000000000001000000000000000000000001000000000000000010000000000000000000000100000010100000000000000000100000000000000000002010000001001000000000000000000000000000000000000000400000100000000000000000400000000000000000000000000000000000000000001000000000010000000000000100000000000000000000000100400000000000100000000000000000000000000000000010000000100000400000000000000000000000201000000000000000000000100000000000000001004000000000000000000000000000000000000000000000000000000000000000000000000000100000000011000000000000010010000000000000100000010000000000000000100000000000000000100000000000001000000000000040000000000000100000000020100000010010000000),
    (true, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false, 0x10000000000001010000000000000100000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000001000000000000000100100000000000000010000000000000000000000010000001000000000000000000000000000000001000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000100000000000000000000000000001000000000000000000000000010000010010000000020000000000000000000001000000000000000000000000000000000000000000000000100000000000000100000000000001000000100000000000000000000000000010000000000000000000000100000000000000000000000000000000000000000000000000000100000000000000010000000000000000001000000000000000000000000000000000000000100000010000000002000000000000000000000000000000000001000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000010000000000000001000000000100000000000000000000000000000000000000010000000000000000),
    (false, 0x10000000000000000000000000000000000000001000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000001014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false, 0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000),
    (false, 0x1000000000000000001000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000100000000000000000000000000000000000000000000000000000000000),
    (false, 0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000100000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000),
    (false, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000100000000),
    (false, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000100000000000000000000000000000000),
    (true, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  ] }

def rankCert_00000001011 : StratifiedCert :=
  { w := [false, false, false, false, false, false, false, true, false, true, true],
    K := 8,
    k := 3,
    levels := [
    (true, 0x4000000040000000400000004000000000000000400000004000000040000000),
    (false, 0x40400000000000004040000000000000400000000000000004400000000000),
    (true, 0x4004004444000404000400044404000044040044000000040004000444),
    (false, 0x100010000000000010000000000010001000100000000000100000000000100),
    (true, 0x100000000000000000000000000000000000000000000000000)
  ] }

def rankCert_000000010111 : StratifiedCert :=
  { w := [false, false, false, false, false, false, false, true, false, true, true, true],
    K := 8,
    k := 3,
    levels := [
    (true, 0x404040444000444044004044404044404040444400004040440040404040444),
    (false, 0x10001000116000000420100000201000100010040160100005201000006010),
    (false, 0x1000000000000000100000000000100000000000000000000000000000000),
    (true, 0x1000000000000000000000000000000010000000000000000)
  ] }

def rankCert_0000000011101 : StratifiedCert :=
  { w := [false, false, false, false, false, false, false, false, true, true, true, false, true],
    K := 10,
    k := 4,
    levels := [
    (true, 0x2000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000),
    (false, 0x2080000020000000000200000100000020000000010000000000000000000000200000000000000020000000000000000000008000000000000000000000000020800080000000000002000001000000200000000100000000000000010000002002),
    (true, 0x200000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000002000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000),
    (false, 0x200000000000000000000000000000002000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000),
    (false, 0x100000000000000000000000200008001000002000000000000000000000002000000000000000000000000020000000000000200000001000000000200000000000000000000000000000002000000010000020000000000000000000000000100000000000000000000000000000000000002000000000000000000000000),
    (false, 0x80000000800000000000000000000000000000000000000000000000000000010000000080000000020080000000800000000000000000000000000080000000000000008000000000000000000000000000000000000000000000020000000000000000800000000200000200008000000000000000000000000002000000),
    (false, 0x200800000000000000000000000000000010000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000100000000000000000000000000000000000000000000000080000000000000000000800000),
    (false, 0x8000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000008000000000),
    (true, 0x8000000000000000000080000000000080000000800000000000800000000000800000000000000000000000000080000000000080000000800000000000000080000000000000000000800000000000000000008000000000000000000000008000000000000000000000000000800000000000000000000000000000),
    (false, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false, 0x100000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000100020000000000000000000000000001000000000000000000000000000000010002000000000000),
    (false, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  ] }

def rankCert_00000000011101 : StratifiedCert :=
  { w := [false, false, false, false, false, false, false, false, false, true, true, true, false, true],
    K := 10,
    k := 4,
    levels := [
    (true, 0x2000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000),
    (false, 0x2080000020000000000200000000000020000000000000000000000000000000200200000000000020000000000000000000000000000000000000000000000020800000200000000002000000000000200000000000000000000000000000002002),
    (false, 0x200000000000000020000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000010020000001000000002000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000),
    (true, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (false, 0x10000000000000001000000000000000100800000000000000000000000000000000000000000000000000000000000010000000200000000000000000000000100000000000000000000000000000000008000000000000100000000000000000000000000000000000000000000000100000000000000010000),
    (false, 0x200008000000002000000000102000000000002000000000000000000000000000000000000000200000001000000000200000000000000000000000000000002000002000000020000000001020000000000000000000000000000000000000000000000000002000000000100000000000000),
    (true, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000),
    (false, 0x10000000000000000000000000000000000000000000100000000000000000080000000000000000000000000000000000000000000010000000000000000000100000000000000000000000000000001000000000001000000000000000000010002000000000000),
    (false, 0x1000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
    (true, 0x800000000200800080000000000000000000000000008000800000000000800080000000020000000000000000000000000000000000800080000000000000008000000000008000800000000000000000000000000000020000000000008000800000000200800200000000000000000000000000008002800000),
    (true, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  ] }

def rankCert_0000000101011 : StratifiedCert :=
  { w := [false, false, false, false, false, false, false, true, false, true, false, true, true],
    K := 12,
    k := 7,
    levels := [
    (true, 0x200000002000020002000000220000002000020000002200000002002020000022000000200022000000020000000000200002000000220000000000200022000200000020000200020000000000000020000000000020000000020000000200220000000000220000000200000022002000000000000200020000002000000020000000000002000200000022002200200000000000020002000200202000000200000020002200000000000000000020000200000022000000000000002200020000002000020002000000220000002000000000002200000000000020020022000000000022000000020000002200200000000000220002000000200000002200000020000200000000000000000020000200000022000000000020000000200000002000020000000200000022000000020000002200020000002000220000000000000002000200000022000000200000000000020000000200002002000200000000002200000000000000000020000200000022000000000000000000200000000000020002000000220022002000000000000200020002002020000002000000200022000000000000000000200002000000220000000000000020000200000020000200020000002200000020000000000022000000000000200200220000000000220000000200000022002000000000002200020000002)
  ] }

def rankCert_00000000101011 : StratifiedCert :=
  { w := [false, false, false, false, false, false, false, false, true, false, true, false, true, true],
    K := 8,
    k := 3,
    levels := [
    (true, 0x2202200220002002020220002000200220022002000020000202200020000002),
    (false, 0x4150414040004040414040004411010001500140400140004100400040110100),
    (false, 0x100000000000000000000000000000000000000000000000000),
    (true, 0x4000000000000000000000000000000040000000000000000000000)
  ] }

theorem rankCert_00000001_ok : rankCert_00000001.check = true := by decide +kernel
theorem rankCert_00000001011_ok : rankCert_00000001011.check = true := by decide +kernel
theorem rankCert_000000010111_ok : rankCert_000000010111.check = true := by decide +kernel
theorem rankCert_0000000011101_ok : rankCert_0000000011101.check = true := by decide +kernel
theorem rankCert_00000000011101_ok : rankCert_00000000011101.check = true := by decide +kernel
theorem rankCert_0000000101011_ok : rankCert_0000000101011.check = true := by decide +kernel
theorem rankCert_00000000101011_ok : rankCert_00000000101011.check = true := by decide +kernel

/-- **`0^7 1`, below the `q ≥ 9` of `Rule30WhiteEndNine` (every nonzero finite configuration):**
period-8 word `0^7 1` (`00000001`) is excluded in every column `j` of every nonzero finite
configuration, for every transient. -/
theorem not_eventually_00000001_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) :
    ¬ EventuallyWordAt x j [false, false, false, false, false, false, false, true] :=
  not_eventually_stratified_finite hfin hne j rankCert_00000001 rankCert_00000001_ok

/-- **`0^7 1`, below the `q ≥ 9` of `Rule30WhiteEndNine` (single-seed center column):**
period-8 word `0^7 1` (`00000001`) is never an eventual repeating word of the center column. -/
theorem not_eventually_00000001 :
    ¬ EventuallyWord [false, false, false, false, false, false, false, true] :=
  not_eventually_stratified rankCert_00000001 rankCert_00000001_ok

/-- **Period-11 word `0^7 1011`** (below `Rule30PaddedWords` `r ≥ 9`) excluded for every column
of every nonzero finite configuration. -/
theorem not_eventually_00000001011_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) :
    ¬ EventuallyWordAt x j [false, false, false, false, false, false, false, true, false, true, true] :=
  not_eventually_stratified_finite hfin hne j rankCert_00000001011 rankCert_00000001011_ok

theorem not_eventually_00000001011 :
    ¬ EventuallyWord [false, false, false, false, false, false, false, true, false, true, true] :=
  not_eventually_stratified rankCert_00000001011 rankCert_00000001011_ok

/-- **Period-12 word `0^7 10111`** (below `Rule30WhitePad10111` `r ≥ 9`) excluded for every column
of every nonzero finite configuration. -/
theorem not_eventually_000000010111_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) :
    ¬ EventuallyWordAt x j [false, false, false, false, false, false, false, true, false, true, true, true] :=
  not_eventually_stratified_finite hfin hne j rankCert_000000010111 rankCert_000000010111_ok

theorem not_eventually_000000010111 :
    ¬ EventuallyWord [false, false, false, false, false, false, false, true, false, true, true, true] :=
  not_eventually_stratified rankCert_000000010111 rankCert_000000010111_ok

/-! ### Part 6: Highlighted Combined Infinite-Family Corollaries -/

/-- **Sharpening (`0^r 101`, `49 → 9`)**: excluded for all `r ≥ 9` in every column of
every nonzero finite configuration. -/
theorem not_eventually_zeros_101_ge9_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 9 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r false ++ [true, false, true]) :=
  not_eventually_whiteParamTable_finite hfin hne j (whiteParamTable[0]) (by simp [whiteParamTable]) r hr

/-- **Sharpening (`0^r 1101`, `11 → 9`)**: excluded for all `r ≥ 9` in every column of
every nonzero finite configuration. -/
theorem not_eventually_zeros_1101_ge9_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 9 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r false ++ [true, true, false, true]) :=
  not_eventually_whiteParamTable_finite hfin hne j (whiteParamTable[2]) (by simp [whiteParamTable]) r hr

/-- **Sharpening (`0^r 11101`, `69 → 8`, combined parametric + stratified rank)**:
excluded for all `r ≥ 8` in every column of every nonzero finite configuration. -/
theorem not_eventually_zeros_11101_ge8_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 8 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r false ++ [true, true, true, false, true]) := by
  by_cases h8 : r = 8
  · subst h8
    exact not_eventually_stratified_finite hfin hne j rankCert_0000000011101 rankCert_0000000011101_ok
  · by_cases h9 : r = 9
    · subst h9
      exact not_eventually_stratified_finite hfin hne j rankCert_00000000011101 rankCert_00000000011101_ok
    · exact not_eventually_whiteParamTable_finite hfin hne j (whiteParamTable[6])
        (by simp [whiteParamTable]) r (show 10 ≤ r by omega)

/-- **Sharpening (`0^r 101011`, `74 → 7`, combined parametric + stratified rank)**:
excluded for all `r ≥ 7` in every column of every nonzero finite configuration. -/
theorem not_eventually_zeros_101011_ge7_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 7 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r false ++ [true, false, true, false, true, true]) := by
  by_cases h7 : r = 7
  · subst h7
    exact not_eventually_stratified_finite hfin hne j rankCert_0000000101011 rankCert_0000000101011_ok
  · by_cases h8 : r = 8
    · subst h8
      exact not_eventually_stratified_finite hfin hne j rankCert_00000000101011 rankCert_00000000101011_ok
    · exact not_eventually_whiteParamTable_finite hfin hne j (whiteParamTable[13])
        (by simp [whiteParamTable]) r (show 9 ≤ r by omega)


/-! ### Part 1: Parametric Stratified Rank Certificates (`FParamStratifiedCert`) -/

/-- A bit-parallel parametric stratified rank certificate for `a^r ++ u` (`r ≥ r0`).
Each entry `(isHold, mask, wMask)` in `levels` carries its own saturated `a^{≥r0}` envelope
`wMask` and either strictly drops rank (`isHold = false`) or stays at or below its rank while
forcing `col 1` constant at every white phase (`isHold = true`). -/
structure FParamStratifiedCert where
  a : Bool
  r0 : Nat
  u : List Bool
  K : Nat
  warmups : List Nat
  levels : List (Bool × Nat × Nat)

def pCumMask : List (Bool × Nat × Nat) → Nat
  | [] => 0
  | (_, m, _) :: rest => m ||| pCumMask rest

def checkParamLevels (K : Nat) (a : Bool) (r0 : Nat) (u : List Bool) :
    Nat → List (Bool × Nat × Nat) → Bool
  | _, [] => true
  | cum, (isHold, mask, wMask) :: rest =>
    let wOk := subMask (fIterN K a r0 mask) wMask && subMask (fimage K a wMask) wMask
    let post := fApplyWord K u wMask
    let lvlOk :=
      if isHold then
        subMask post (cum ||| mask) &&
        (if a then true else checkWhiteSteps K r0 mask && constBit0 K wMask) &&
        checkWordConst K u wMask
      else
        subMask post cum
    wOk && lvlOk && checkParamLevels K a r0 u (cum ||| mask) rest

def FParamStratifiedCert.check (c : FParamStratifiedCert) : Bool :=
  decide (1 ≤ c.K) && decide (1 ≤ c.r0) &&
    match runWarmups c.K c.a c.r0 c.u c.warmups (fullSet c.K) with
    | none => false
    | some Sinv =>
      subMask Sinv (pCumMask c.levels) &&
      checkParamLevels c.K c.a c.r0 c.u 0 c.levels

def pLevelMem (levels : List (Bool × Nat × Nat)) (h r : Nat) : Prop :=
  ∃ isHold mask wMask, levels[h]? = some (isHold, mask, wMask) ∧ mask.testBit r = true

theorem pCumMask_or_eq (acc : Nat) : ∀ (lvls : List (Bool × Nat × Nat)),
    ∀ r, (acc ||| pCumMask lvls).testBit r = true →
      acc.testBit r = true ∨ ∃ h, h < lvls.length ∧ pLevelMem lvls h r
  | [], r, h => Or.inl (by simpa [pCumMask] using h)
  | (isHold, mask, wMask) :: rest, r, h => by
    unfold pCumMask at h
    rw [Nat.testBit_or, Nat.testBit_or] at h
    cases ha : acc.testBit r with
    | true => exact Or.inl rfl
    | false =>
      rw [ha, Bool.false_or] at h
      cases hm : mask.testBit r with
      | true => exact Or.inr ⟨0, by simp, isHold, mask, wMask, rfl, hm⟩
      | false =>
        rw [hm, Bool.false_or] at h
        have h' : (0 ||| pCumMask rest).testBit r = true := by simpa using h
        rcases pCumMask_or_eq 0 rest r h' with h0 | ⟨hidx, hlt, ih, m, wm, hget, hbit⟩
        · simp at h0
        · exact Or.inr ⟨hidx + 1, by simp; omega, ih, m, wm, hget, hbit⟩

theorem checkParamLevels_step (K : Nat) (a : Bool) (r0 : Nat) (u : List Bool) :
    ∀ (lvls : List (Bool × Nat × Nat)) (acc h : Nat) (isHold : Bool) (mask wMask : Nat),
      checkParamLevels K a r0 u acc lvls = true →
      lvls[h]? = some (isHold, mask, wMask) →
      subMask (fIterN K a r0 mask) wMask = true ∧
      subMask (fimage K a wMask) wMask = true ∧
      (if isHold then
        subMask (fApplyWord K u wMask) (acc ||| pCumMask (lvls.take h) ||| mask) = true ∧
        (if a then true else checkWhiteSteps K r0 mask && constBit0 K wMask) = true ∧
        checkWordConst K u wMask = true
       else
        subMask (fApplyWord K u wMask) (acc ||| pCumMask (lvls.take h)) = true)
  | [], _, _, _, _, _, _, hget => by simp at hget
  | (ih0, m0, wm0) :: rest, acc, 0, isHold, mask, wMask, hchk, hget => by
    simp at hget
    rcases hget with ⟨rfl, rfl, rfl⟩
    unfold checkParamLevels at hchk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
    refine ⟨hchk.1.1.1, hchk.1.1.2, ?_⟩
    cases ih0
    · simpa [pCumMask] using hchk.1.2
    · simpa [pCumMask, Bool.and_eq_true, and_assoc] using hchk.1.2
  | (ih0, m0, wm0) :: rest, acc, h + 1, isHold, mask, wMask, hchk, hget => by
    unfold checkParamLevels at hchk
    rw [Bool.and_eq_true] at hchk
    have hih := checkParamLevels_step K a r0 u rest (acc ||| m0) h isHold mask wMask hchk.2 hget
    have heq : (acc ||| m0) ||| pCumMask (rest.take h) =
        acc ||| pCumMask (((ih0, m0, wm0) :: rest).take (h + 1)) := by
      simp only [List.take_succ_cons, pCumMask]
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_or, Bool.or_assoc]
    rwa [heq] at hih

/-- **Soundness of `FParamStratifiedCert` for every configuration with a leftmost black cell
and any column `j`.** -/
theorem not_eventually_fParamStratified_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (c : FParamStratifiedCert) (hcheck : c.check = true) :
    ∀ r, c.r0 ≤ r → ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) := by
  unfold FParamStratifiedCert.check at hcheck
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcheck
  have hK : 1 ≤ c.K := of_decide_eq_true hcheck.1.1
  have hr0 : 1 ≤ c.r0 := of_decide_eq_true hcheck.1.2
  cases hrun : runWarmups c.K c.a c.r0 c.u c.warmups (fullSet c.K) with
  | none => rw [hrun] at hcheck; cases hcheck.2
  | some Sinv =>
    rw [hrun] at hcheck
    have hrest := hcheck.2
    rw [Bool.and_eq_true] at hrest
    have hcap : subMask Sinv (pCumMask c.levels) = true := hrest.1
    have hlvls : checkParamLevels c.K c.a c.r0 c.u 0 c.levels = true := hrest.2
    intro r hr ⟨T, hT⟩
    let w := List.replicate r c.a ++ c.u
    have hwlen : w.length = r + c.u.length := by simp [w]
    have hwpos : 0 < w.length := by omega
    have hcper : ∀ t, T ≤ t → evol x (t + w.length) j = evol x t j := by
      intro t ht
      rw [hT t ht, hT (t + w.length) (by omega),
        show t + w.length - T = (t - T) + w.length by omega, Nat.add_mod_right]
    have hdrv : ∀ m s, s < r + c.u.length →
        evol x (T + m * (r + c.u.length) + s) j = w.getD s false := by
      intro m s hs
      rw [hT _ (by omega), hwlen,
        show T + m * (r + c.u.length) + s - T = s + m * (r + c.u.length) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    let T1 := T + c.warmups.length * (r + c.u.length)
    let strip (m : Nat) : Nat := encRowAt x (T1 + m * (r + c.u.length)) j c.K
    have heStrip : ∀ m, EncAt x c.K (T1 + m * (r + c.u.length)) j (strip m) :=
      fun m => encAt_encRowAt x c.K (T1 + m * (r + c.u.length)) j
    have encAt_eq : ∀ {t r1 r2}, EncAt x c.K t j r1 → EncAt x c.K t j r2 → r1 = r2 := by
      intro t r1 r2 h1 h2
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < c.K
      · rw [h1.2 i hi, h2.2 i hi]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1.1 (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2.1 (Nat.pow_le_pow_right (by omega) (by omega)))]
    -- Strip 0 lies in some level
    have h0_mem : ∃ h, h < c.levels.length ∧ pLevelMem c.levels h (strip 0) := by
      have he0 := encAt_encRowAt x c.K T j
      have hfull : (fullSet c.K).testBit (encRowAt x T j c.K) = true := by
        rw [testBit_fullSet]; exact decide_eq_true he0.1
      obtain ⟨r', he', hS'⟩ := encAt_runWarmups c.a c.r0 c.u hr c.warmups T _ (fullSet c.K) Sinv
        hrun he0 hfull (fun m s _ hs => hdrv m s hs)
      have hr'_eq : r' = strip 0 := encAt_eq he' (by simpa [T1] using heStrip 0)
      rw [hr'_eq] at hS'
      have hcum : (0 ||| pCumMask c.levels).testBit (strip 0) = true := by
        simpa using subMask_mem hcap hS'
      rcases pCumMask_or_eq 0 c.levels (strip 0) hcum with h0 | hmem
      · simp at h0
      · exact hmem
    -- One-period transition from level h
    have hstep_level : ∀ m h, h < c.levels.length → pLevelMem c.levels h (strip m) →
        ∃ h', h' ≤ h ∧ h' < c.levels.length ∧ pLevelMem c.levels h' (strip (m + 1)) ∧
          (h' = h → ∃ mask wMask, c.levels[h]? = some (true, mask, wMask) ∧
            mask.testBit (strip m) = true ∧
            subMask (fIterN c.K c.a c.r0 mask) wMask = true ∧
            subMask (fimage c.K c.a wMask) wMask = true ∧
            (if c.a then true else checkWhiteSteps c.K c.r0 mask && constBit0 c.K wMask) = true ∧
            checkWordConst c.K c.u wMask = true) := by
      intro m h hlt ⟨isHold, mask, wMask, hget, hbit⟩
      obtain ⟨hentry, hclosed, hspec⟩ := checkParamLevels_step c.K c.a c.r0 c.u c.levels 0 h isHold mask wMask hlvls hget
      obtain ⟨rW, heW, hW⟩ := encAt_ge_run c.a c.r0 mask wMask hentry hclosed hr (heStrip m) hbit (fun s hs => by
        rw [show T1 + m * (r + c.u.length) + s = T + (c.warmups.length + m) * (r + c.u.length) + s by
          simp [T1, Nat.add_mul]; omega]
        rw [hdrv (c.warmups.length + m) s (by omega), getD_replicate_append_left c.a c.u r s hs])
      obtain ⟨r', he', hpost⟩ := encAt_fApplyWord c.u (T1 + m * (r + c.u.length) + r) rW wMask heW hW (fun s hs => by
        rw [show T1 + m * (r + c.u.length) + r + s = T + (c.warmups.length + m) * (r + c.u.length) + (r + s) by
          simp [T1, Nat.add_mul]; omega]
        rw [hdrv (c.warmups.length + m) (r + s) (by omega), getD_replicate_append_right c.a c.u r s])
      have hr'_eq : r' = strip (m + 1) := encAt_eq he' (by
        rw [show T1 + m * (r + c.u.length) + r + c.u.length = T1 + (m + 1) * (r + c.u.length) by
          rw [Nat.succ_mul]; omega]
        exact heStrip (m + 1))
      rw [hr'_eq] at hpost
      cases isHold with
      | false =>
        have hsub : subMask (fApplyWord c.K c.u wMask) (0 ||| pCumMask (c.levels.take h)) = true := hspec
        have hmem := subMask_mem hsub hpost
        rcases pCumMask_or_eq 0 (c.levels.take h) (strip (m + 1)) hmem with h0 | ⟨h', hh'lt, ih', m', wm', hget', hbit'⟩
        · simp at h0
        · have hh'_lt_h : h' < h := by rw [List.length_take] at hh'lt; omega
          have hget_full : c.levels[h']? = some (ih', m', wm') := by
            rw [List.getElem?_take_of_lt hh'_lt_h] at hget'; exact hget'
          exact ⟨h', by omega, by omega, ⟨ih', m', wm', hget_full, hbit'⟩, fun heq => absurd heq (by omega)⟩
      | true =>
        obtain ⟨hsub, hwhiteA, hwhiteU⟩ := hspec
        have hmem := subMask_mem hsub hpost
        rw [Nat.testBit_or] at hmem
        cases hm' : mask.testBit (strip (m + 1)) with
        | true =>
          exact ⟨h, Nat.le_refl h, hlt, ⟨true, mask, wMask, hget, hm'⟩,
            fun _ => ⟨mask, wMask, hget, hbit, hentry, hclosed, hwhiteA, hwhiteU⟩⟩
        | false =>
          rw [hm', Bool.or_false] at hmem
          rcases pCumMask_or_eq 0 (c.levels.take h) (strip (m + 1)) hmem with h0 | ⟨h', hh'lt, ih', m', wm', hget', hbit'⟩
          · simp at h0
          · have hh'_lt_h : h' < h := by rw [List.length_take] at hh'lt; omega
            have hget_full : c.levels[h']? = some (ih', m', wm') := by
              rw [List.getElem?_take_of_lt hh'_lt_h] at hget'; exact hget'
            exact ⟨h', by omega, by omega, ⟨ih', m', wm', hget_full, hbit'⟩, fun heq => absurd heq (by omega)⟩
    -- Build nonincreasing rank trajectory via Nat.rec
    have htraj : ∃ rk : Nat → Nat, (∀ m, rk m < c.levels.length ∧ pLevelMem c.levels (rk m) (strip m)) ∧
        (∀ m, rk (m + 1) ≤ rk m) ∧
        (∀ m, rk (m + 1) = rk m → ∃ mask wMask, c.levels[rk m]? = some (true, mask, wMask) ∧
          mask.testBit (strip m) = true ∧
          subMask (fIterN c.K c.a c.r0 mask) wMask = true ∧
          subMask (fimage c.K c.a wMask) wMask = true ∧
          (if c.a then true else checkWhiteSteps c.K c.r0 mask && constBit0 c.K wMask) = true ∧
          checkWordConst c.K c.u wMask = true) := by
      let P (m h : Nat) : Prop := h < c.levels.length ∧ pLevelMem c.levels h (strip m)
      have h0 : ∃ h, P 0 h := h0_mem
      let build : (m : Nat) → { h : Nat // P m h } :=
        Nat.rec ⟨Classical.choose h0, Classical.choose_spec h0⟩ fun m prev =>
          let hnext := hstep_level m prev.1 prev.2.1 prev.2.2
          ⟨Classical.choose hnext, (Classical.choose_spec hnext).2.1, (Classical.choose_spec hnext).2.2.1⟩
      refine ⟨fun m => (build m).1, fun m => (build m).2, fun m => ?_, fun m heq => ?_⟩
      · exact (Classical.choose_spec (hstep_level m (build m).1 (build m).2.1 (build m).2.2)).1
      · exact (Classical.choose_spec (hstep_level m (build m).1 (build m).2.1 (build m).2.2)).2.2.2 heq
    obtain ⟨rk, _, hmono, hhold⟩ := htraj
    obtain ⟨M0, hstab⟩ := nat_noninc_stabilizes rk hmono
    obtain ⟨mask, wMask, hgetM0, _, hentryM0, hclosedM0, hwhiteAM0, hwhiteUM0⟩ :=
      hhold M0 (hstab (M0 + 1) (by omega))
    have hinMask : ∀ m, M0 ≤ m → mask.testBit (strip m) = true := by
      intro m hm
      have heq1 : rk m = rk M0 := hstab m hm
      have heq2 : rk (m + 1) = rk m := by rw [hstab (m + 1) (by omega), heq1]
      obtain ⟨mask', wMask', hget', hbit', _, _, _, _⟩ := hhold m heq2
      rw [heq1, hgetM0] at hget'
      injection hget' with hp
      have : mask = mask' := congrArg (fun p => p.2.1) hp
      rwa [this]
    let T2 := T1 + M0 * (r + c.u.length)
    have hphase : ∀ s, s < r + c.u.length →
        ∃ b : Bool, ∀ q, orCol x j (T2 + q * (r + c.u.length) + s) = b := by
      intro s hs
      have hT2_eq : ∀ q, T2 + q * (r + c.u.length) = T1 + (M0 + q) * (r + c.u.length) := by
        intro q; simp [T2, Nat.add_mul]; omega
      have hevAt : ∀ q s', s' < r + c.u.length →
          evol x (T2 + q * (r + c.u.length) + s') j = w.getD s' false := by
        intro q s' hs'
        rw [show T2 + q * (r + c.u.length) + s' =
          T + (c.warmups.length + M0 + q) * (r + c.u.length) + s' by
            simp [T2, T1, Nat.add_mul]; omega]
        exact hdrv (c.warmups.length + M0 + q) s' hs'
      by_cases hws : w.getD s false = true
      · refine ⟨true, fun q => ?_⟩
        unfold orCol; rw [hevAt q s hs, hws]; rfl
      · have hwf : w.getD s false = false := by cases h : w.getD s false <;> simp_all
        by_cases hsr : s < r
        · have ha_false : c.a = false := by
            have := getD_replicate_append_left c.a c.u r s hsr
            change w.getD s false = c.a at this
            rw [hwf] at this; exact this.symm
          have hwhiteA' : checkWhiteSteps c.K c.r0 mask = true ∧ constBit0 c.K wMask = true := by
            rw [ha_false] at hwhiteAM0; simpa [Bool.and_eq_true] using hwhiteAM0
          by_cases hsr0 : s < c.r0
          · obtain ⟨b, hb⟩ := constBit0_exists c.K (fIterN c.K false s mask)
              (checkWhiteSteps_ok c.K c.r0 mask s hwhiteA'.1 hsr0)
            refine ⟨b, fun q => ?_⟩
            obtain ⟨r_s, he_s, hS_s⟩ := encAt_fIterN false s (T1 + (M0 + q) * (r + c.u.length))
              (strip (M0 + q)) mask (heStrip (M0 + q)) (hinMask (M0 + q) (by omega)) (fun i hi => by
                rw [← hT2_eq q, hevAt q i (by omega), getD_replicate_append_left c.a c.u r i (by omega), ha_false])
            rw [← hT2_eq q] at he_s
            unfold orCol; rw [hevAt q s hs, hwf, Bool.false_or]
            have hcol1 := he_s.2 0 (by omega)
            rw [hb r_s he_s.1 hS_s] at hcol1; simpa using hcol1.symm
          · obtain ⟨b, hb⟩ := constBit0_exists c.K wMask hwhiteA'.2
            refine ⟨b, fun q => ?_⟩
            have hentry' : subMask (fIterN c.K false c.r0 mask) wMask = true := by rwa [ha_false] at hentryM0
            have hclosed' : subMask (fimage c.K false wMask) wMask = true := by rwa [ha_false] at hclosedM0
            obtain ⟨r_s, he_s, hW_s⟩ := encAt_ge_run false c.r0 mask wMask hentry' hclosed' (by omega : c.r0 ≤ s)
              (heStrip (M0 + q)) (hinMask (M0 + q) (by omega)) (fun i hi => by
                rw [← hT2_eq q, hevAt q i (by omega), getD_replicate_append_left c.a c.u r i (by omega), ha_false])
            rw [← hT2_eq q] at he_s
            unfold orCol; rw [hevAt q s hs, hwf, Bool.false_or]
            have hcol1 := he_s.2 0 (by omega)
            rw [hb r_s he_s.1 hW_s] at hcol1; simpa using hcol1.symm
        · let i := s - r
          have hi : i < c.u.length := by omega
          have hui : c.u.getD i false = false := by
            have := getD_replicate_append_right c.a c.u r i
            rw [show r + i = s by omega] at this
            change w.getD s false = c.u.getD i false at this
            rw [hwf] at this; exact this.symm
          obtain ⟨b, hb⟩ := constBit0_exists c.K (fApplyWord c.K (c.u.take i) wMask)
            (checkWordConst_ok c.K c.u wMask i hwhiteUM0 hi hui)
          refine ⟨b, fun q => ?_⟩
          obtain ⟨rW, heW, hW⟩ := encAt_ge_run c.a c.r0 mask wMask hentryM0 hclosedM0 hr
            (heStrip (M0 + q)) (hinMask (M0 + q) (by omega)) (fun k hk => by
              rw [← hT2_eq q, hevAt q k (by omega), getD_replicate_append_left c.a c.u r k hk])
          obtain ⟨r_s, he_s, hU_s⟩ := encAt_fApplyWord (c.u.take i) (T1 + (M0 + q) * (r + c.u.length) + r)
            rW wMask heW hW (fun k hk => by
              have hkl : k < i := by rw [List.length_take] at hk; omega
              rw [← hT2_eq q, show T2 + q * (r + c.u.length) + r + k = T2 + q * (r + c.u.length) + (r + k) by omega,
                hevAt q (r + k) (by omega), getD_replicate_append_right c.a c.u r k, getD_take c.u i k hkl])
          have hlen_take : (c.u.take i).length = i := by rw [List.length_take]; omega
          rw [hlen_take, ← hT2_eq q,
            show T2 + q * (r + c.u.length) + r + i = T2 + q * (r + c.u.length) + s by omega] at he_s
          unfold orCol; rw [hevAt q s hs, hwf, Bool.false_or]
          have hcol1 := he_s.2 0 (by omega)
          rw [hb r_s he_s.1 hU_s] at hcol1; simpa using hcol1.symm
    refine Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero j ⟨T, w.length, hwpos, hcper⟩
      ⟨T2, w.length, hwpos, fun t ht => ?_⟩
    have hd := Nat.div_add_mod (t - T2) (r + c.u.length)
    have hlt : (t - T2) % (r + c.u.length) < r + c.u.length := Nat.mod_lt _ (by omega)
    obtain ⟨b, hb⟩ := hphase ((t - T2) % (r + c.u.length)) hlt
    have ht1 : t = T2 + ((t - T2) / (r + c.u.length)) * (r + c.u.length) + (t - T2) % (r + c.u.length) := by
      rw [Nat.mul_comm] at hd; omega
    have ht2 : t + w.length = T2 + ((t - T2) / (r + c.u.length) + 1) * (r + c.u.length) + (t - T2) % (r + c.u.length) := by
      rw [hwlen, Nat.succ_mul]; omega
    rw [ht2, hb _, ht1, hb _]

/-- **Every nonzero finite configuration**: `FParamStratifiedCert` excludes `a^r ++ u` for all `r ≥ r0`. -/
theorem not_eventually_fParamStratified_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (c : FParamStratifiedCert) (hcheck : c.check = true) :
    ∀ r, c.r0 ≤ r → ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne
  exact not_eventually_fParamStratified_leftmost hlo hzero j c hcheck

/-- **Single-seed center column**: `FParamStratifiedCert` excludes `a^r ++ u` for all `r ≥ r0`. -/
theorem not_eventually_fParamStratified (c : FParamStratifiedCert) (hcheck : c.check = true) :
    ∀ r, c.r0 ≤ r → ¬ EventuallyWord (List.replicate r c.a ++ c.u) := by
  intro r hr hew
  have hlo : seed0 0 = true := rfl
  have hzero : ∀ p, p < 0 → seed0 p = false := fun p hp => by
    unfold seed0; simp [show p ≠ 0 by omega]
  exact not_eventually_fParamStratified_leftmost hlo hzero 0 c hcheck r hr
    ((eventuallyWordAt_seed0_iff _).2 hew)

/-! ### Part 2: 12 Parametric-Stratified Tightenings (`0^r 1^5` to `r ≥ 8`, `0^r 1^6` to `14`, `0^r 1^8` to `16`, etc.) -/

def stratParamTable : List FParamStratifiedCert := [
  { a := false, r0 := 8, u := [true, true, true, true, true], K := 12, warmups := [0x2028302aa120222820290222a020202aa828202b20200222202800208028222a0060202a0020222120088022202002222828a0232020002220280262a020222920281022a020202820280222a0202029802020280020022220280022202802220060202a802022292008802221200222a828a0222020102220280262a028222b2008200a2120022020290222a020222aa808a00a20200220202000228020202b002000228020202920088002202000208020202100200022202800622028022220281022a020202820280202a0202029802020280020022220290022202802220060202a802022282008802221200222a828a0222020102220280262a028222b2028302aa120222820290222a020202aa828202b20200222202800208028222a0060202a0020222120088022202002222828a0232020002220280262a020222920281022a020202820280222a0202029802020280020022220280022202802220060202a802022292008802221200222a828a0222020102220280262a028222b2008200a2120022020290222a020222aa808a00a20200220202000228020202b002000228020202920088002202000208020202100200022202800622028022220281022a020202820280202a0202029802020280020022220290022202802220060202a802022282008802221200222a828a0222020102220280262a028222b, 0x2028202aa020202820280022a020202a2028202a20200022202800208020200a0020202a002020202008002220200022202820222020002220280022a020202820280022a020202820280022a0202028002020280020002220280022202000220020202a802020282008002220200022202820222020002220280022a020202a2008200a2020002020280022a020202a2008200a20200020202000228020202a002000228020202820080002202000200020202000200022202800222020002220280022a02020282028000220202028002020280020002220280022202000220020202a802020282008002220200022202820222020002220280022a020202a2028202aa020202820280022a020202a2028202a20200022202800208020200a0020202a002020202008002220200022202820222020002220280022a020202820280022a020202820280022a0202028002020280020002220280022202000220020202a802020282008002220200022202820222020002220280022a020202a2008200a2020002020280022a020202a2008200a20200020202000228020202a002000228020202820080002202000200020202000200022202800222020002220280022a02020282028000220202028002020280020002220280022202000220020202a802020282008002220200022202820222020002220280022a020202a, 0x2028202a20202028202800222020202a2028202220200020202800200020200a002020220020202020080022202000222028202220200022202800222020202820280022202020282028002220202028002020200020002020280022202000220020202a0020202820080022202000222020202220200020202800222020202a2008200a20200020202800222020202a2008200220200020202000200020202a002000220020202820080002202000200020202000200022200800222020002220200022202020282028000220202028002020200020002020280022202000220020202a0020202820080022202000222020202220200022202800202020202a2028202a20202028202800222020202a2028202220200020202800200020200a002020220020202020080022202000222028202220200022202800222020202820280022202020282028002220202028002020200020002020280022202000220020202a0020202820080022202000222020202220200020202800222020202a2008200a20200020202800222020202a2008200220200020202000200020202a002000220020202820080002202000200020202000200022200800222020002220200022202020282028000220202028002020200020002020280022202000220020202a0020202820080022202000222020202220200022202800202020202a], levels := [(true, 0x400000004000000040000000000000000000000040000000400000004000000040000000400000000000000040000000000000004000000040000000400000004000000040000000400000000000000000000000400000000000000040000000400000004000000000000000400000000000000040000000400000004000000000000000400000004000000000000000000000004000000040000000000000004000000000000000000000004000000000000000400000000000000040000000400000004000000040000000000000000000000040000000000000004000000040000000400000000000000040000000000000004000000040000000400000004000000040000000400000000000000000000000400000004000000040000000400000004000000000000000400000000000000040000000400000004000000040000000400000004000000000000000000000004000000000000000400000004000000040000000000000004000000000000000400000004000000040000000000000004000000040000000000000000000000040000000400000000000000040000000000000000000000040000000000000004000000000000000400000004000000040000000400000000000000000000000400000000000000040000000400000004000000000000000400000000000000040000000400000004000, 0x2020000000202000202000000020202020200000002000000020000000202000002000000020200000000000002000202020000000200000002000000020202020200000002020002020000000202020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020200000000020000000200000002020202000000000200000002000000020200000200000000020002000000000200020002000000020000000000000002000202020000000202000202000000020002000200000002000000000000000200020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020000020000000202000000000000020002020200000002000000020000000202020202000000020200020200000002020200020000000200000000000000020002000200000002020002000000000200020202000000020000000200000002020202000000000200000002000000020202020000000002000000020000000202000002000000000200020000000002000200020000000200000000000000020002020200000002020002020000000200020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020), (false, 0x1000140000000400100014001000000010000400100004000000100010001000100010000000040000040400000010001000040000000000100010000400000010001400000000001004140000000000000000001000040000000400100000001000100000000400100004000000100010000400000004001000100000001000100004000000040000001400100000001000040000000404100010001000000010001000000000001004000000001000000000000000040000000000000000001000140000000000100404000000000000000000100004000000040010000000000010000000040010000400000010001000040000000400100010000000000010001400000004001000140010000000100004001000040000001000100010001000100000000400000404000000100010000400000000001000100004000000100014000000000010041400000000000000000010000400000004001000000010001000000004001000040000001000100004000000040010001000000010001000040000000400000414001000000010000400000004001000100010000000100010000000000010040000000010000000000000000400000000000000000010001400000000001004040000000000000000001000040000000400100000000000100000000400100404000000100010000400000004001000100000, 0x2020000000202000202000000020202020200000002000000020000000202000002000000020200000000000002000202020000000200000002000000020202020200000002020002020000000202020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020200000000020000000200000002020202000000000200000002000000020200000200000000020002000000000200020002000000020000000000000002000202020000000202000202000000020002000200000002000000000000000200020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020000020000000202000000000000020002020200000002000000020000000202020202000000020200020200000002020200020000000200000000000000020002000200000002020002000000000200020202000000020000000200000002020202000000000200000002000000020202020000000002000000020000000202000002000000000200020000000002000200020000000200000000000000020002020200000002020002020000000200020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020), (false, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2020000000200000002000200020202020200000002000000020002000202000002000000020200000000000002000000020000000200000002000000020202020200000002000000020000000202020002000000020000000000020002000200020000000202000200000000020000000000000002000000020000000202020200000000020000000200020002020002000000000200000002000200020200000200000000020000000000000200000002000000020000000000020002000202020000000200000002000000020002000200000002000000000002000200020002000000020200020000000002000000000000000200000002000000020202020200000002000000020002000202020202000000020000000200020002020000020000000202000000000000020000000200000002000000020000000202020202000000020000000200000002020200020000000200000000000200020002000200000002020002000000000200000000000000020000000200000002020202000000000200000002000200020200020000000002000000020002000202000002000000000200000000000002000000020000000200000000000200020002020200000002000000020000000200020002000000020000000000020002000200020000000202000200000000020000000000000002000000020000000202020), (true, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000, 0x2020000000202000202000200020202020200000002000000020002000202000002000000020200000000020002000202020000000200000002000000020202020200000002020002020000000202020002000000020000000000020002000200020000000202000200000200020002020200000002000000020002000202020200000000020000000200020002020202000000000200000002000200020200000200000000020002000000000200020002000000020000000000020002000202020000000202000202000000020002000200000002000000000002000200020002000000020200020000020002000202020000000200000002000200020202020200000002020002020002000202020202000000020000000200020002020000020000000202000000000200020002020200000002000000020000000202020202000000020200020200000002020200020000000200000000000200020002000200000002020002000002000200020202000000020000000200020002020202000000000200000002000200020202020000000002000000020002000202000002000000000200020000000002000200020000000200000000000200020002020200000002020002020000000200020002000000020000000000020002000200020000000202000200000200020002020200000002000000020002000202020), (false, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000, 0x2020000000202000202000000020202020200000002000000020002000202000002000000020200020000000002000202020002000200000002000000020202020200000002020000020000000202020002000000020000000000020002000200020000000202000200000000020002020200020002000000020002000202020200000000020000020200000002020202000000000200000002000200020200000200000000020000000000000200020002000200020000000000020002000202020000000202000002000000020002000200000002000000000002000200020002000000020200020000000002000202020002000200000002000200020202020200000002020002020000000202020202000000020000000200020002020000020000000202000200000000020002020200020002000000020000000202020202000000020200000200000002020200020000000200000000000200020002000200000002020002000000000200020202000200020000000200020002020202000000000200000202000000020202020000000002000000020002000202000002000000000200000000000002000200020002000200000000000200020002020200000002020000020000000200020002000000020000000000020002000200020000000202000200000000020002020200020002000000020002000202020), (true, 0x40004000004040000000400000000000004000004040400000000000000000004000400000404000000000000000400000400000400000004000400000000000400040000000000040000000004000000040000000404000000040000000000040004000004040004000400000004000004000000040400040004000004000004000000000404000000040000000000000000000000040000000000000400000400040000000000000000000000040000040000040404000000040000000000040004000000000004000000000400000000000000040400000004000400000000000400000404000400040000000400000400000004040004000400000400000400040000040400000004000000000000040000040404000000000000000000040004000004040000000000000004000004000004000000040004000000000004000400000000000400000000040000000400000004040000000400000000000400040000040400040004000000040000040000000404000400040000040000040000000004040000000000000000000000000000000400040000000000000004000400000000000000000000000400000400000404040000000400000000000400040000000000040000000004000000040000000404000000040004000000000004000004040004000000000004000004000000040400040004000004, 0x2028202a20202028202800222020202a2028202220200020202800200020200a002020220020202020080022202000222028202220200022202800222020202820280022202020282028002220202028002020200020002020280022202000220020202a0020202820080022202000222020202220200020202800222020202a2008200a20200020202800222020202a2008200220200020202000200020202a002000220020202820080002202000200020202000200022200800222020002220200022202020282028000220202028002020200020002020280022202000220020202a0020202820080022202000222020202220200022202800202020202a2028202a20202028202800222020202a2028202220200020202800200020200a002020220020202020080022202000222028202220200022202800222020202820280022202020282028002220202028002020200020002020280022202000220020202a0020202820080022202000222020202220200020202800222020202a2008200a20200020202800222020202a2008200220200020202000200020202a002000220020202820080002202000200020202000200022200800222020002220200022202020282028000220202028002020200020002020280022202000220020202a0020202820080022202000222020202220200022202800202020202a)] },
  { a := false, r0 := 14, u := [true, true, true, true, true, true], K := 10, warmups := [0x28683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a028222128683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a0282221, 0x2020200000202000202000200020202020202000002000000020002000202020002020000020200020000020002000202020200000200000002000200020202020202000002020002020002000202020202020000020000000200020002020200020200000202000200000200020002020202000002000000020002000202020], levels := [(true, 0x4000400040000000000000004000000040004000000000000000400040000000400000004000000000004000000000004000400000000000000040004000000040004000400000000000000040000000400040000000000000004000400000004000000040000000000040000000000040004000000000000000400040000, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020), (false, 0x8000800000008000004000000000800080008040000000008040000000000000000080000000804080400000000000008000004000000000800000000000004080008000000080000040000000008000800080400000000080400000000000000000800000008040804000000000000080000040000000008000000000000040, 0x20000000202000002000000020202000200000002000000020000000202020002000000020200000000000002000200020000000200000002000000020202000200000002020000020000000202020002000000020000000200000002020200020000000202000000000000020002000200000002000000020000000202020), (true, 0x4000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000, 0x2020200000202000202000200020202020202000002000000020002000202020002020000020200020000020002000202020200000200000002000200020202020202000002020002020002000202020202020000020000000200020002020200020200000202000200000200020002020202000002000000020002000202020)] },
  { a := false, r0 := 16, u := [true, true, true, true, true, true, true, true], K := 10, warmups := [0x28683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a028222128683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a0282221, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020], levels := [(true, 0x400040004000000040004000000000000000400040000000400040004000000040000000400000000000400040000000000040004000000040004000400000004000400040000000400040000000000000004000400000004000400040000000400000004000000000004000400000000000400040000000400040004, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020)] },
  { a := false, r0 := 10, u := [true, false, false, false, true], K := 12, warmups := [0x20283028a120202820290022a020202a282020292020002220280020002820020060202a0020202120080022202002222828202120200022202800622020202120281020a020202820280022a0202029002020280020002220280022202802220060202a80202029200800222120022228282020202010222020006220202021200820082120002020210022a020222a28082008202000202020002200202023002000228020202920080002202000200020202100200022202800602028002020281020a02020282028000220202029002020280020002220290022202802220060202a8020202820080022212002222828202020201022202000622020202120283028a120202820290022a020202a282020292020002220280020002820020060202a0020202120080022202002222828202120200022202800622020202120281020a020202820280022a0202029002020280020002220280022202802220060202a80202029200800222120022228282020202010222020006220202021200820082120002020210022a020222a28082008202000202020002200202023002000228020202920080002202000200020202100200022202800602028002020281020a02020282028000220202029002020280020002220290022202802220060202a80202028200800222120022228282020202010222020006220202021, 0x20282028a020202820280022a020202a202020282020002220280020002020020020202a0020202020080022202002222020202000200022202800202020202020280020a020202820280022a0202028002020280020002220280022202002220020202a80202028200800222020022220202020002000222020002020202020200820082020002020200022a020222a20002008202000202020002000202022002000228020202820080002202000200020202000200022202800202020002020200020a02020282028000220202028002020280020002220280022202002220020202a8020202820080022202002222020202000200022202000202020202020282028a020202820280022a020202a202020282020002220280020002020020020202a0020202020080022202002222020202000200022202800202020202020280020a020202820280022a0202028002020280020002220280022202002220020202a80202028200800222020022220202020002000222020002020202020200820082020002020200022a020222a20002008202000202020002000202022002000228020202820080002202000200020202000200022202800202020002020200020a02020282028000220202028002020280020002220280022202002220020202a80202028200800222020022220202020002000222020002020202020, 0x2028202020202028202800222020202a202020202020002020280020002020020020202200202020200800222020002220202020002000202028002000202020202800202020202820280022202020280020202000200020202800220020002200202022002020282008002220200022202020200020002020200020202020202008200020200020202000220020202a200020002020002020200020002020020020002200002028200800022020002000202020002000202028002000200020202000202020202820280002202000280020202000200020202800220020002200202022002020282008002220200022202020200020002020200020202020202028202020202028202800222020202a202020202020002020280020002020020020202200202020200800222020002220202020002000202028002000202020202800202020202820280022202020280020202000200020202800220020002200202022002020282008002220200022202020200020002020200020202020202008200020200020202000220020202a20002000202000202020002000202002002000220000202820080002202000200020202000200020202800200020002020200020202020282028000220200028002020200020002020280022002000220020202200202028200800222020002220202020002000202020002020202020, 0x2020202020202028202000202020202820202020202000202028002000202000002020200020202020080020202000202020202000200020202800200020202020200020202020282020002000202028002020200020002020280020002000200020202000202028200800200020002020202020002000202020002000202020200020002020002020200020002020282000200020200020202000200020200000200020000020282008000020200020002020200020002020280020002000202020002020202028202000000020002800202020002000202028002000200020002020200020202820000020002000202020202000200020202000200020202020202020202020282020002020202028202020202020002020280020002020000020202000202020200800202020002020202020002000202028002000202020202000202020202820200020002020280020202000200020202800200020002000202020002020282008002000200020202020200020002020200020002020202000200020200020202000200020202820002000202000202020002000202000002000200000202820080000202000200020202000200020202800200020002020200020202020282020000000200028002020200020002020280020002000200020202000202028200000200020002020202020002000202020002000202020], levels := [(true, 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000, 0x200000000000000000000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000020000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000000000000020000000000000000000000000000000200000002000000000000000000000000000000000000000000000000000000020000000000000002000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000002000000020000000000000002000000000000000000000000000000020000000200000000000000000000000200000000000000000000000000000002000000020000000200000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000200000002000000000000000200000000000000000000000000000002000000020000000000000000000000000000000000000000000000000000000200000000000000020000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000), (false, 0x400000000000000040004000000000004000000000000000001040004000000040000000000000000000000000000000500000000010000040104000000000004000000000100000400040000000400000000000000000000000001040000000400000000000000040000000000000005000000000000000400040000000000040000000000000000000400000000000400000000000000040104000400000004000000000000000400000000000000010000000000000000000000000000000400000000010000040000000000040000000000000000000000000004000000000000000100000004000000000000000500000000000000040004000000000004000000000000000400040000000000040000000000000000010400040000000400000000000000000000000000000005000000000100000401040000000000040000000001000004000400000004000000000000000000000000010400000004000000000000000400000000000000050000000000000004000400000000000400000000000000000004000000000004000000000000000401040004000000040000000000000004000000000000000100000000000000000000000000000004000000000100000400000000000400000000000000000000000000040000000000000000000000040000000000000005000000000000000400040000000, 0x20000000200000000000000000000000000000002000000020000000000000002000000020000000000000000000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000000000000020000000000000000000000000000000200000002000000000000000200000000000000000000000000000000000000020000000000000002000000020000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000002000000020000000200000002000000000000000000000000000000020000000200000000000000020000000200000000000000000000000000000002000000020000000200000002000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000200000002000000000000000200000000000000000000000000000002000000020000000000000002000000000000000000000000000000000000000200000000000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000), (false, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000100000000000000000400000000000000000000000000000001000000000000000000000000000000000000000000000000010000000000000000000000000001000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000001000000000000000004000000000000000000000000000000010000000000000000000000000000000000000000000000000100000000000000000000000000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000000000000000001000000000000000000000000000000000000000000000000000, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000000000000020000000200000000000000000000000200000002000000000000000200000000000000000000000200000000000000020000000000000002000000020000000200000002000000000000000000000002000000000000000000000000000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000002000000020000000200000000000000000000000200000000000000000000000000000002000000000000000200000000000000020000000200000002000000000000000200000002000000000000000000000002000000020000000000000002000000000000000000000002000000000000000200000000000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000), (false, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000001000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20000000200000000000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000000000002000000020000000000000000000000020000000000000000000000020000000200000000000000020000000000000002000000020000000000000000000000020000000000000000000000000000000200000002000000000000000200000000000000000000000200000000000000020000000000000002000000000000000200000002000000000000000000000002000000000000000000000000000000020000000000000000000000000000000200000002000000020000000200000002000000000000000000000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000000000000020000000200000000000000000000000200000000000000000000000200000002000000000000000200000000000000020000000200000000000000000000000200000000000000000000000000000002000000020000000000000002000000000000000000000002000000000000000200000000000000020000000000000002000000020000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000020000000200000), (true, 0x1000000000000000100000000000000000000000000000000000000010000000100000000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000010000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000100000001000000010000000000000001000000000000000000000000000000000000000100000001000000000000000000000001000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000100000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000001000000010, 0x20000000202000002000000020202000200000002000000020000000202000002000000020200000000000002000200020000000200000002000000020202000200000002020000020000000202020002000000020000000000000002000200020000000202000000000000020002000200000002000000020000000202020000000000020000000200000002020200000000000200000002000000020200000200000000020000000000000200020002000000020000000000000002000200020000000202000002000000020002000200000002000000000000000200020002000000020200000000000002000200020000000200000002000000020202000200000002020000020000000202020002000000020000000200000002020000020000000202000000000000020002000200000002000000020000000202020002000000020200000200000002020200020000000200000000000000020002000200000002020000000000000200020002000000020000000200000002020200000000000200000002000000020202000000000002000000020000000202000002000000000200000000000002000200020000000200000000000000020002000200000002020000020000000200020002000000020000000000000002000200020000000202000000000000020002000200000002000000020000000202020), (false, 0x40000000000000000000000000000000000040000000000000000000000000004000000000000000001040000000000000000000000000000010100000000000400000000000000000001000000010000000000000000000000000000000001040000000000000000010000040000000000000000000000000101000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000100000000000000000000000000000001000000000000040000000000000000010100000000000000040000000000000000000000000104000000000000000001040004000000000000000000000000010100000000000400000000000000000000000000000000000400000000000000000000000000040000000000000000010400000000000000000000000000000101000000000004000000000000000000010000000100000000000000000000000000000000010400000000000000000100000400000000000000000000000001010000000000000000000000000000000000000000000000000000000000000001000000000004000000000000000001000000000000000000000000000000010000000000000400000000000000000101000000000000000400000000000000000000000001040000000000000000010400040000000000000000000000000101000, 0x20000000200000002000000020200000200000002000000020000000202000002000000020000000000000002000000020000000200000002000000020202000200000002000000020000000202000002000000020000000000000002000200020000000200000000000000020000000200000002000000020000000202020000000000020000000200000002020000000000000200000002000000020200000200000000000000000000000200000002000000020000000000000002000200020000000200000002000000020000000200000002000000000000000200020002000000020000000000000002000000020000000200000002000000020202000200000002000000020000000202000002000000020000000200000002020000020000000200000000000000020000000200000002000000020000000202020002000000020000000200000002020000020000000200000000000000020002000200000002000000000000000200000002000000020000000200000002020200000000000200000002000000020200000000000002000000020000000202000002000000000000000000000002000000020000000200000000000000020002000200000002000000020000000200000002000000020000000000000002000200020000000200000000000000020000000200000002000000020000000202020), (false, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20000000202020202000000020200000000000002000200020002000202000002000000020200000000020002000200020000000200000002000000020202020200000002020202020000000202000000020000020000000000020002000200020000000200000000000200020002000202000002000000020000000200020000000000020002000200000002020000000000000200020002000200020200000200000000020002000000000200020002000000020000000000000002000202020000000202000202000000020000000002000002000000000000000200020002000000020000000000020002000200020200000200000002000000020000000200000002020202020000000202000000000000020002000200020002020000020000000202000000000200020002000200000002000000020000000202020202000000020202020200000002020000000200000200000000000200020002000200000002000000000002000200020002020000020000000200000002000200000000000200020002000000020200000000000002000200020002000202000002000000000200020000000002000200020000000200000000000000020002020200000002020002020000000200000000020000020000000000000002000200020000000200000000000200020002000202000002000000020000000200000), (true, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2020000000202020202000200020202020200000002000200020002000202000002020000020200000000020002000202020200000200020002000000020202020200000002020202020000000202020002020000020000000000020002000200020200000202000200000200020002020202000002000200020002000202020200020000020002000200020002020202000000000200020002000200020200000200000000020002000000000200020002020000020000000000020002000202020000000202020202000000020002000202000002000000000002000200020002020000020200020000020002000202020200000200020002000200020202020200000002020202020002000202020202000000020002000200020002020000020200000202000000000200020002020202000002000200020000000202020202000000020202020200000002020200020200000200000000000200020002000202000002020002000002000200020202020000020002000200020002020202000200000200020002000200020202020000000002000200020002000202000002000000000200020000000002000200020200000200000000000200020002020200000002020202020000000200020002020000020000000000020002000200020200000202000200000200020002020202000002000200020002000202020), (false, 0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000, 0x2020200020202028202000200020202820202000202000200028002000202000002020000020202020000020002000202020202000200020002800000020202020200000202020282020000000202028002020000020002000080020002000200020200000202020200000200020002020202020002000200020002000202020200020002020002020200020002020282000200020200020002000200020200000200000000020282000000000200020002020200020002000080020002000202020000020202028202000000020002800202000002000200008002000200020002020000020202020000020002000202020202000200020002000200020202020202000202020282020002000202028202020002020002000280020002020000020200000202020200000200020002020202020002000200028000000202020202000002020202820200000002020280020200000200020000800200020002000202000002020202000002000200020202020200020002000200020002020202000200020200020202000200020202820002000202000200020002000202000002000000000202820000000002000200020202000200020000800200020002020200000202020282020000000200028002020000020002000080020002000200020200000202020200000200020002020202020002000200020002000202020), (true, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2020000000202020202000002020000000002000202000200020002000202000002000200020200000080020202000200020000000200000202800000020202020200000002020202020000000200000000020000020002020000020002000000020000000200000000800200020002000202000002000000020000000202020200000000020002000200000002000000000200020200020002000200020200000200020000020002008000020200020002000000020000020080000002000202020000000202000202000000020000000002000002000202000002000200000002000200020000000000020002000200020200000200000002000000020202020200000002020202020000020200000000020002020002000200020002020000020002000202000000800202020002000200000002000002028000000202020202000000020202020200000002000000000200000200020200000200020000000200000002000000008002000200020002020000020000000200000002020202000000000200020002000000020000000002000202000200020002000202000002000200000200020080000202000200020000000200000200800000020002020200000002020002020000000200000000020000020002020000020002000000020002000200000000000200020002000202000002000000020000000202020), (true, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2020000000202028202000200020002800202020002000002020002000202000002000000020202020000020002000200020202000200000002000000020202020200000002020282020000000200028002020200020000020000020002000000020000000202028200000200020002000202020002000000020000000202020200000000020002020200020002000080000000000200000202000200020200000200000000020282000000000200020002020200020000000000000002000202020000000202028202000000020002800202020002000002000002000200000002000000020202820000020002000200020202000200000002000000020202020200000002020282020002000200028002020200020000020200020002020000020000000202020200000200020002000202020002000000020000000202020202000000020202820200000002000280020202000200000200000200020000000200000002020282000002000200020002020200020000000200000002020202000000000200020202000200020000800000000002000002020002000202000002000000000202820000000002000200020202000200000000000000020002020200000002020282020000000200028002020200020000020000020002000000020000000202028200000200020002000202020002000000020000000202020)] },
  { a := false, r0 := 8, u := [true, true, true, false, true], K := 10, warmups := [0x2868b02aa120222820290222a120222ba828a02b2020022220290262a028222b0060302a802022292009802221200222a828a0232020102220280262a028222b2868b02aa120222820290222a120222ba828a02b2020022220290262a028222b0060302a802022292009802221200222a828a0232020102220280262a028222b, 0x2028a02aa020222820280222a020202aa028a02a2020022220280222a020222a0020202a802022282008802220200022a028a0222020002220280222a020222a2028a02aa020222820280222a020202aa028a02a2020022220280222a020222a0020202a802022282008802220200022a028a0222020002220280222a020222a, 0x2028a028a020202820280222a020202aa028a0282020002220280222a020202a0020202a802020282008802220200022a028a0202020002220280222a02020282028a028a020202820280222a020202aa028a0282020002220280222a020202a0020202a802020282008802220200022a028a0202020002220280222a0202028, 0x2028a028a020202820280022a020202aa028a0282020002220280022a020202a0020202a802020282008802220200022a028a0202020002220280022a02020282028a028a020202820280022a020202aa028a0282020002220280022a020202a0020202a802020282008802220200022a028a0202020002220280022a0202028, 0x20282028a020202820280022a0202028202820282020002220280022a02020280020202a802020282008002020200020202820202020002220280022a020202820282028a020202820280022a0202028202820282020002220280022a02020280020202a802020282008002020200020202820202020002220280022a0202028], levels := [(true, 0x200000002000000020000000000000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000002000000020000000200000000000000000000000200000002000000020000000200000002000000000000000200000000000000020000000200000002000, 0x20000000202000002000000020200000200000002000000020000000202000002000000020200000000000002000000020000000200000002000000020200000200000002020000020000000202000002000000020000000200000002020000020000000202000000000000020000000200000002000000020000000202000), (false, 0x10000010000000000000201800002000100000100000000000082000000000000000201000100000000000100010200000001010000000201000200000000000100000100000000000002018000020001000001000000000000820180000000000002010001000000000001000102000000000100010000000002, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020), (true, 0x8000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000, 0x2020000000202000202000200020002000200000002000000020000000202000002000000020200020000020002000200020200000200000002000000020202020200000002020002020002000200020002000000020000000200000002020000020000000202000200000200020002000202000002000000020000000202020), (true, 0x80008000800000000200800280000000000080000000800002008002800000008000800080000000020080020000000080008000000080000200800080000000800080008000000002008002800000000000800000008000020080028000000000008000800000000200800200000000800080000000800002008002800000, 0x2028202820202028202800202020202820282028202000202028002020202028002020280020202820080020202000202028202020200020202800202020202820282028202020282028002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028), (false, 0x100010000000000000000000001000000000100000000010000010000010000010000000000000000000000000100000000000000010000000001000000000001000100000000000000000000010000000001000000000100000100000100000000000000000001000000000001000000000000000100010000000000010000, 0x2020202020202020202000202020202020202020202000202020002020202020002020200020202020000020202000202020202020200020202000202020202020202020202020202020002020202020202020202020002020200020202020200020202000202020200000202020002020202020202000202020002020202020), (true, 0x1000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20282028a020202020200022a0202020202820082020002220280022a02020200020202a802020202008002020200020202820002020002220280022a020202020282028a020202020200022a0202020202820082020002220280022a02020200020202a802020202008002020200020202820002020002220280022a0202020)] },
  { a := false, r0 := 13, u := [true, false, false, false, true, true], K := 10, warmups := [0x28683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a028222128683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a0282221, 0x2020200000202020202000200020202020202000002000200020002000202020002020000020200020000020002000202020200000200020002000200020202020202000002020202020002000202020202020000020002000200020002020200020200000202000200000200020002020202000002000200020002000202020], levels := [(true, 0x8000800000008000000000000000800080008000000000008000000000008000000080000000800080000000000000008000800000000000800000000000800080008000000080000000000000008000800080000000000080000000000080000000800000008000800000000000000080008000000000008000000000008000, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020), (false, 0x4000400040000000000000084000000840004000000000000000400800000000400040084000000000000000000000080000000000000000000040080000000040004000400000000000000840000008400040000000000000004008000000004000400840000000000000000000000800000000000000000000000800000, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020), (true, 0x4000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000400000000, 0x2020000000202000202000200020202020200000002000000020002000202020002000000020200020000020002000202020000000200000002000200020202020200000002020002020002000202020202000000020000000200020002020200020000000202000200000200020002020200000002000000020002000202020), (false, 0x800000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000000000000000, 0x20000000202000202000200020002000200000002000000020000000202000002000000020200020000020002000200020000000200000002000000020202000200000002020002020002000200020002000000020000000200000002020000020000000202000200000200020002000200000002000000020000000202020), (false, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2020000000202000202000200020202020200000002000000020002000202020002000000020200020000020002000202020000000200000002000200020202020200000002020002020002000202020202000000020000000200020002020200020000000202000200000200020002020200000002000000020002000202020), (true, 0x40000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000, 0x2020200000202020202000200020202020202000002000200020002000202020002020000020200020000020002000202020200000200020002000200020202020202000002020202020002000202020202020000020002000200020002020200020200000202000200000200020002020202000002000200020002000202020)] },
  { a := false, r0 := 17, u := [true, false, false, true, true, true], K := 12, warmups := [0x20203008a1202000202100208020202028200009002000022028002000282000006020080020200100000020002002202820200100200022002000400020202120201000a02020202020000080202021002000080020000200280020002802200060200a802020012000002001200220282020000020102200200060002020212000200821200000202100208020222028000008002000002020002000202001002000008000200120000000002000200020200100200022002000600028002020201000a02020202020000000200021002000080020000200290020002802200060200a8020200020000020012002202820000000201022002000600020202120203008a1202000202100208020202028200009002000022028002000282000006020080020200100000020002002202820200100200022002000400020202120201000a02020202020000080202021002000080020000200280020002802200060200a802020012000002001200220282020000020102200200060002020212000200821200000202100208020222028000008002000002020002000202001002000008000200120000000002000200020200100200022002000600028002020201000a02020202020000000200021002000080020000200290020002802200060200a80202000200000200120022028200000002010220020006000202021, 0x20000000202000202000000020202000200000002000000020002000202000002000000020200000000020002000200020000000200000002000000020202020200000002020002020000000202020002000000020000000000020002000200020000000202000200000200020002000200000002000000020000000202020000000000020000000200000002020200000000000200000002000200020200000200000000020002000000000200020002000000020000000000000002000202020000000202000202000000020002000200000002000000000000000200020002000000020200020000020002000200020000000200000002000000020202000200000002020002020000000202020002000000020000000200020002020000020000000202000000000200020002000200000002000000020000000202020202000000020200020200000002020200020000000200000000000200020002000200000002020002000002000200020002000000020000000200000002020200000000000200000002000000020202000000000002000000020002000202000002000000000200020000000002000200020000000200000000000000020002020200000002020002020000000200020002000000020000000000000002000200020000000202000200000200020002000200000002000000020000000202020], levels := [(true, 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000100010000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000001000100000000000000000000000000000001000000000000000000000000000100010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000100000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000100010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000001000100000000000000000000000000010000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000010001000000000000000000000000000000010000000000000000000000000001000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000001000100000000000000000000000000, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000000000000020000000200000000000000000000000200000002000000000000000200000000000000000000000200000000000000020000000000000002000000020000000200000002000000000000000000000002000000000000000200000000000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000002000000020000000200000000000000000000000200000000000000020000000000000002000000000000000200000000000000020000000200000002000000000000000200000002000000000000000000000002000000020000000000000002000000000000000000000002000000000000000200000000000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000), (false, 0x100000000000000000000000000000000000000100001000000100000000000000000001000010000000000000000000000000010000100000010000000000001000000000000000000000000000000000000001000000000000000000000000100000010000100000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000010000000000001000000100001000000000000000000000000001000010000000000000000000100000000000000000000000000000000000000100000000000000000000000010000001000000000000000000000000000000010000000000000000000000001000000000000000000000000000000000000001000010000001000000000000000000010000100000000000000000000000000100001000000100000000000010000000000000000000000000000000000000010000000000000000000000001000000100001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000001000010000000000000000000000000010000100000000000000000001000000000000000000000000000000000000001000000000000000000000000100000010000000000000000000000000000000100000000000100, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000000000000020000000200000000000000000000000200000002000000000000000200000000000000000000000200000000000000020000000000000002000000020000000200000002000000000000000000000002000000000000000200000000000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000002000000020000000200000000000000000000000200000000000000020000000000000002000000000000000200000000000000020000000200000002000000000000000200000002000000000000000000000002000000020000000000000002000000000000000000000002000000000000000200000000000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000), (true, 0x100000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20000000202000202000000020202000200000002000000020002000202000002000000020200000000020002000200020000000200000002000000020202020200000002020002020000000202020002000000020000000000020002000200020000000202000200000200020002000200000002000000020000000202020000000000020000000200000002020200000000000200000002000200020200000200000000020002000000000200020002000000020000000000000002000202020000000202000202000000020002000200000002000000000000000200020002000000020200020000020002000200020000000200000002000000020202000200000002020002020000000202020002000000020000000200020002020000020000000202000000000200020002000200000002000000020000000202020202000000020200020200000002020200020000000200000000000200020002000200000002020002000002000200020002000000020000000200000002020200000000000200000002000000020202000000000002000000020002000202000002000000000200020000000002000200020000000200000000000000020002020200000002020002020000000200020002000000020000000000000002000200020000000202000200000200020002000200000002000000020000000202020)] },
  { a := false, r0 := 8, u := [true, false, true, false, true, true], K := 12, warmups := [0x2028302aa120222820290222a020202aa828202b20200222202800208028222a0060202a0020222120088022202002222828a0232020002220280262a020222920281022a020202820280222a0202029802020280020022220280022202802220060202a802022292008802221200222a828a0222020102220280262a028222b2008200a2120022020290222a020222aa808a00a20200220202000228020202b002000228020202920088002202000208020202100200022202800622028022220281022a020202820280202a0202029802020280020022220290022202802220060202a802022282008802221200222a828a0222020102220280262a028222b2028302aa120222820290222a020202aa828202b20200222202800208028222a0060202a0020222120088022202002222828a0232020002220280262a020222920281022a020202820280222a0202029802020280020022220280022202802220060202a802022292008802221200222a828a0222020102220280262a028222b2008200a2120022020290222a020222aa808a00a20200220202000228020202b002000228020202920088002202000208020202100200022202800622028022220281022a020202820280202a0202029802020280020022220290022202802220060202a802022282008802221200222a828a0222020102220280262a028222b, 0x2028202820202028202802222020202a2028202020200020202800200020200a002020220020202020088022202000222028a02020200022202802222020202820280020202020282028022220202028002020200020002020280022202000220020202a0020202820088022202000222020a02020200020202802222020202a2008200820200020202802222020202a2008a00020200020202000200020202a002000220020202820088002202000200020202000200022202800222020002220200020202020282028020220202028002020200020002020280022202000220020202a0020202820088022202000222020a02020200022202802202020202a2028202820202028202802222020202a2028202020200020202800200020200a002020220020202020088022202000222028a02020200022202802222020202820280020202020282028022220202028002020200020002020280022202000220020202a0020202820088022202000222020a02020200020202802222020202a2008200820200020202802222020202a2008a00020200020202000200020202a002000220020202820088002202000200020202000200022202800222020002220200020202020282028020220202028002020200020002020280022202000220020202a0020202820088022202000222020a02020200022202802202020202a, 0x2028202820202028202802222020202a2020202020200020202800200020200a002020220020202020088022202000222020a02020200022202802200020202820280020202020282028022220202028002020200020002020280022202000220020202a0020202820088022202000222020a02020200020202002202020202a2008200820200020202002222020202a2000a00020200020202000200020202a002000220020202820088002202000200020202000200022202800200020002220200020202020282028020220202028002020200020002020280022202000220020202a0020202820088022202000222020a02020200022202002202020202a2028202820202028202802222020202a2020202020200020202800200020200a002020220020202020088022202000222020a02020200022202802200020202820280020202020282028022220202028002020200020002020280022202000220020202a0020202820088022202000222020a02020200020202002202020202a2008200820200020202002222020202a2000a00020200020202000200020202a002000220020202820088002202000200020202000200022202800200020002220200020202020282028020220202028002020200020002020280022202000220020202a0020202820088022202000222020a02020200022202002202020202a], levels := [(true, 0x200000220002002020020002000200220000002000020000202200000000002020000022000000200022000000000000002200200002000020220002000000202022000200020020200200020002002200000020000200000022000000000000200200220000000000220000000200000022002000020000202200020000002000000020000200002002000200000022002200200002000020020002000000202000000200000020002200000002000000000020000200000022000000000000202200020002002000020002000200220000002000020000002200000000000020020022000000000022000000020000002200200002000020220002000000202000002200020020200200020002002200000020000200002022000000000020200000220000002000220000000000000022002000020000202200020000002020220002000200202002000200020022000000200002000000220000000000002002002200000000002200000002000000220020000200002022000200000020000000200002000020020002000000220022002000020000200200020000002020000002000000200022000000020000000000200002000000220000000000002022000200020020000200020002002200000020000200000022000000000000200200220000000000220000000200000022002000020000202200020000002, 0x2020202020202020202000202020202020202020202000202020002000202000002020200020202020000020202000202020202020200020202000200020202020200020202020202020002020202020002020200020002020200020202000200020202000202020200000202020002020202020202000202020002020202020200020002020002020200020202020202000200020200020202000200020202000200020002020202000000020200020002020200020002020000020002000202020002020202020202000002020202000202020002000202020002020200020002020200020202020000020202000202020202020200020202000202020202020202020202020202020002020202020202020202020002020200020002020000020202000202020200000202020002020202020202000202020002000202020202000202020202020200020202020200020202000200020202000202020002000202020002020202000002020200020202020202020002020200020202020202000200020200020202000202020202020002000202000202020002000202020002000200020202020000000202000200020202000200020200000200020002020200020202020202020000020202020002020200020002020200020202000200020202000202020200000202020002020202020202000202020002020202020), (false, 0x12410000000000010040000001010000120000000100000100000040002000001000000000400001000000000120000100000040014000010000004000000001004000000000000100400000000000001000000001400000000000400020000010400000004000010000000001000001100000400140000100000040002000001201000000400000024000000121000110000040000000000000000000200000004000000000000100000000000000001000000001400001000000400020000100400000000000010000000000000000100100000140000000000040002000001040000000400000000000000100000110000040014000010000004000200000124100000000000100400000010100001200000001000001000000400020000010000000004000010000000001200001000000400140000100000040000000010040000000000001004000000000000010000000014000000000004000200000104000000040000100000000010000011000004001400001000000400020000012010000004000000240000001210001100000400000000000000000002000000040000000000001000000000000000010000000014000010000004000200001004000000000000100000000000000001001000001400000000000400020000010400000004000000000000001000001100000400140000100000040002000, 0x2020002000202020202000200020202020202000002000202020002000202000002020000020202000000020202000202020200000200020202000000020202020200020002020202020002000202020002020000020000020200020202000200020202000202020200000202020002020202000002000202020002000202020200020000020002000200020202020202000000000200020002000200020202000200020002020202000000000200020002020000020000020200020002000202020002000202020202000000020202000202000002000002020002020200020002020200020200020000020202000202020200000200020202000200020202020200020002020202020002000202020202020000020002020200020002020000020200000202020000000202020002020202000002000202020000000202020202000200020202020200020002020200020200000200000202000202020002000202020002020202000002020200020202020000020002020200020002020202000200000200020002000202020202020000000002000200020002000202020002000200020202020000000002000200020200000200000202000200020002020200020002020202020000000202020002020000020000020200020202000200020202000202000200000202020002020202000002000202020002000202020), (false, 0x4000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000, 0x2028002800202028202802222020202a20202020002000202020002000202002002020200020202020088022202000222020a0200020002220200220002020202028002000202028202802022020202800202020002000002020002200200022002020280020202820088022202000222020a0200020002020200220202020202008200800200020202002220020202a2000800000200020202000200020200200200020000020282008800220200020002020200020000220000020002000202020002000202028202802022020002800202020002000002020002200200022002020280020202820088022202000222020a0200020002220200220202020202028002800202028202802222020202a20202020002000202020002000202002002020200020202020088022202000222020a0200020002220200220002020202028002000202028202802022020202800202020002000002020002200200022002020280020202820088022202000222020a0200020002020200220202020202008200800200020202002220020202a2000800000200020202000200020200200200020000020282008800220200020002020200020000220000020002000202020002000202028202802022020002800202020002000002020002200200022002020280020202820088022202000222020a020002000222020022020202020), (false, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2020000000202020202000200020002a0020202000200000202000200020200a00200000002020200000002000200022002020200020000000200000002020282020000000202020202000000020202800202020002000002000002000200002002000000020202820000020002000200020200000200000002000000020202a2000000000200020202000200020000a0000000000200000202000200020202a00200000002020282000000000200020002020200020000000000000002000222020000000202020202000000020202800202020002000002000002000200002002000000020202820000020002000200020200000200000002000000020202a2020000000202020202000200020002a0020202000200000202000200020200a00200000002020200000002000200022002020200020000000200000002020282020000000202020202000000020202800202020002000002000002000200002002000000020202820000020002000200020200000200000002000000020202a2000000000200020202000200020000a0000000000200000202000200020202a00200000002020282000000000200020002020200020000000000000002000222020000000202020202000000020202800202020002000002000002000200002002000000020202820000020002000200020200000200000002000000020202a), (true, 0x4000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000, 0x2020200020202020202000002020200020202000202000200028002000202000002020220020200000080020202000202020000000200020202800000020202020200000202020202020000200202000002020000020002020080020002000200020200200202000000800200020002020202000002000200020002000202020200020002020002000200000002020202000200020200020002000200020200000200022000020002008000020200020002000000020002020080020002000202020000020202000202000020020000000202000002000202008002000200020002020220020200000000020002000202020200000200020002000200020202020202000202020202020000020202000202020002020002000280020002020000020202200202000000800202020002020200000002000202028000000202020202000002020202020200002002020000020200000200020200800200020002000202002002020000008002000200020202020000020002000200020002020202000200020200020002000000020202020002000202000200020002000202000002000220000200020080000202000200020000000200020200800200020002020200000202020002020000200200000002020000020002020080020002000200020202200202000000000200020002020202000002000200020002000202020)] },
  { a := false, r0 := 15, u := [true, false, true, true, false, true], K := 12, warmups := [0x20203008a1202020202100208020202028200009002000222028002000282000006020080020200100000020002002202820200100200022002000400020202120201000a02020202020000080202021002020080020000200280020002802200060200a802020012000002001200220282020000020102200200060002020212000200821200020202100208020222028000008002000202020002000202001002000008000200120000000002000200020200100200022002000600028002020201000a02020202020000000200021002020080020000200290020002802200060200a8020200020000020012002202820200000201022002000600020202120203008a1202020202100208020202028200009002000222028002000282000006020080020200100000020002002202820200100200022002000400020202120201000a02020202020000080202021002020080020000200280020002802200060200a802020012000002001200220282020000020102200200060002020212000200821200020202100208020222028000008002000202020002000202001002000008000200120000000002000200020200100200022002000600028002020201000a02020202020000000200021002020080020000200290020002802200060200a80202000200000200120022028202000002010220020006000202021, 0x2020200000202020202000200020202020200000002000200020002000202000002020000020200000000020002000202020200000200020002000000020202020200000002020202020000000202020002020000020000000000020002000200020200000202000200000200020002020202000002000200020002000202020200020000020002000200020002020202000000000200020002000200020200000200000000020002000000000200020002020000020000000000020002000202020000000202020202000000020002000202000002000000000002000200020002020000020200020000020002000202020200000200020002000200020202020202000002020202020002000202020202000000020002000200020002020000020200000202000000000200020002020202000002000200020000000202020202000000020202020200000002020200020200000200000000000200020002000202000002020002000002000200020202020000020002000200020002020202000200000200020002000200020202020000000002000200020002000202000002000000000200020000000002000200020200000200000000000200020002020200000002020202020000000200020002020000020000000000020002000200020200000202000200000200020002020202000002000200020002000202020], levels := [(true, 0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000, 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000000000000020000000200000000000000000000000200000002000000000000000200000000000000000000000200000000000000020000000000000002000000020000000200000002000000000000000000000002000000000000000000000000000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000200000000000000020000000200000000000000020000000000000002000000020000000200000002000000020000000200000000000000000000000200000000000000000000000000000002000000000000000200000000000000020000000200000002000000000000000200000002000000000000000000000002000000020000000000000002000000000000000000000002000000000000000200000000000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000), (false, 0x1000010000001000000001001000000000000000010000000000010000000000100001000100100000000000010010000000000001000000000001000100100010000100000010000000010010000000000000000100100000000000000000001000000001001000000000000100100000000000010010000000010000000000000000000000100000000100100000000000000000000000100001000000000010000100010010000000000000000000000000000100000000000000010000001000010000001000000000001000000000000000010010000000000000001000100000000100100000000000010010000000000001001000100001000000000010000100000010000000010010000000000000000100000000000100000000001000010001001000000000000100100000000000010000000000010001001000100001000000100000000100100000000000000001001000000000000000000010000000010010000000000001001000000000000100100000000100000000000000000000001000000001001100100000000000000010001000010000000000100001000100100000000000000000000000000001000000000000000100000010000100000010000000000010000000000000000100100000000000000000001000000001001000000000000100100000000000010010001000010, 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000000000000020000000200000000000000000000000200000002000000000000000200000000000000000000000200000000000000020000000000000002000000020000000200000002000000000000000000000002000000000000000000000000000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000200000000000000020000000200000000000000020000000000000002000000020000000200000002000000020000000200000000000000000000000200000000000000000000000000000002000000000000000200000000000000020000000200000002000000000000000200000002000000000000000000000002000000020000000000000002000000000000000000000002000000000000000200000000000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000), (true, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000000000000020000000200000000000000000000000200000002000000000000000200000000000000000000000200000000000000020000000000000002000000020000000200000002000000000000000000000002000000000000000200000000000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000002000000020000000200000000000000000000000200000000000000020000000000000002000000000000000200000000000000020000000200000002000000000000000200000002000000000000000000000002000000020000000000000002000000000000000000000002000000000000000200000000000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000), (false, 0x10000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000000001000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000001000010000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000, 0x20000000200000002000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000000000000020000000200000002000000020000000200000000000000020000000200000002000000000000000200000002000000020000000200000000000000000000000200000002000000020000000000000002000000020000000200000002000000020000000200000002000000000000000200000002000000020000000000000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000000000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000000000000020000000200000002000000000000000200000002000000020000000200000002000000000000000200000002000000020000000000000002000000020000000200000002000000000000000000000002000000020000000200000000000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000000000000020000000200000002000000020000000200000), (false, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000010000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20000000202000002000000020202000200000002000000020000000202000002000000020200000000000002000200020000000200000002000000020202000200000002020000020000000202020002000000020000000000000002000200020000000202000000000000020002000200000002000000020000000202020000000000020000000200000002020200000000000200000002000000020200000200000000020000000000000200020002000000020000000000000002000200020000000202000002000000020002000200000002000000000000000200020002000000020200000000000002000200020000000200000002000000020202000200000002020000020000000202020002000000020000000200000002020000020000000202000000000000020002000200000002000000020000000202020002000000020200000200000002020200020000000200000000000000020002000200000002020000000000000200020002000000020000000200000002020200000000000200000002000000020202000000000002000000020000000202000002000000000200000000000002000200020000000200000000000000020002000200000002020000020000000200020002000000020000000000000002000200020000000202000000000000020002000200000002000000020000000202020), (true, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000, 0x2020000000202020202000200020202020200000002000200020002000202000002020000020200000000020002000202020200000200020002000000020202020200000002020202020000000202020002020000020000000000020002000200020200000202000200000200020002020202000002000200020002000202020200020000020002000200020002020202000000000200020002000200020200000200000000020002000000000200020002020000020000000000020002000202020000000202020202000000020002000202000002000000000002000200020002020000020200020000020002000202020200000200020002000200020202020200000002020202020002000202020202000000020002000200020002020000020200000202000000000200020002020202000002000200020000000202020202000000020202020200000002020200020200000200000000000200020002000202000002020002000002000200020202020000020002000200020002020202000200000200020002000200020202020000000002000200020002000202000002000000000200020000000002000200020200000200000000000200020002020200000002020202020000000200020002020000020000000000020002000200020200000202000200000200020002020202000002000200020002000202020)] },
  { a := false, r0 := 14, u := [true, true, false, true, false, true], K := 12, warmups := [0x20203008a1202020202100208020202028202009002000222028002000282000006020080020200100000020002002202820200100200022202000400020202120201000a02020202020000080202021002020080020000220280020002802200060200a802020012000002001200220282020000020102220200060002020212000200821200020202100208020222028002008002000202020002000202001002000008000200120000000002000200020200100200022202000600028002020201000a02020202020000000200021002020080020000220290020002802200060200a8020200020000020012002202820200000201022202000600020202120203008a1202020202100208020202028202009002000222028002000282000006020080020200100000020002002202820200100200022202000400020202120201000a02020202020000080202021002020080020000220280020002802200060200a802020012000002001200220282020000020102220200060002020212000200821200020202100208020222028002008002000202020002000202001002000008000200120000000002000200020200100200022202000600028002020201000a02020202020000000200021002020080020000220290020002802200060200a80202000200000200120022028202000002010222020006000202021, 0x2020200000202020202000200020202020202000002000202020002000202000002020000020200000000020002000202020200000200020202000000020202020200000002020202020000000202020002020000020000020000020002000200020200000202000200000200020002020202000002000202020002000202020200020000020002000200020002020202000200000200020002000200020200000200000000020002000000000200020002020000020000020000020002000202020000000202020202000000020002000202000002000002000002000200020002020000020200020000020002000202020200000200020202000200020202020202000002020202020002000202020202020000020002020200020002020000020200000202000000000200020002020202000002000202020000000202020202000000020202020200000002020200020200000200000200000200020002000202000002020002000002000200020202020000020002020200020002020202000200000200020002000200020202020002000002000200020002000202000002000000000200020000000002000200020200000200000200000200020002020200000002020202020000000200020002020000020000020000020002000200020200000202000200000200020002020202000002000202020002000202020, 0x2020200000202020202000200020202020202000002000202020002000202000002020000020200000000020002000202020200000200020202000000020202020200000002020202020000000202020002020000020000020000020002000200020200000202000200000200020002020202000002000200020002000202020200020000020002000200020002020202000200000200020002000200020200000200000000020002000000000200020002020000020000020000020002000202020000000202020202000000020002000202000002000002000002000200020002020000020200020000020002000202020200000200020002000200020202020202000002020202020002000202020202020000020002020200020002020000020200000202000000000200020002020202000002000202020000000202020202000000020202020200000002020200020200000200000200000200020002000202000002020002000002000200020202020000020002000200020002020202000200000200020002000200020202020002000002000200020002000202000002000000000200020000000002000200020200000200000200000200020002020200000002020202020000000200020002020000020000020000020002000200020200000202000200000200020002020202000002000200020002000202020], levels := [(true, 0x100000001000000000000000100000001000000000000000000010001000000010000000100000000000100000000000100010000000000000001000100000000000100010000000000000001000000010000000000000000000100000000000100000000000000000001000000000001000100000000000000010001000000010000000000000000000000010000000100010000000000000000000100000000000000010000000000010000000000010000000000000000000100000000000000010001000000000000000100000001000000000000000000010000000000010000000000000000000100000000000100010000000000000001000100000001000000010000000000000001000000010000000000000000000100010000000100000001000000000001000000000001000100000000000000010001000000000001000100000000000000010000000100000000000000000001000000000001000000000000000000010000000000010001000000000000000100010000000100000000000000000000000100000001000100000000000000000001000000000000000100000000000100000000000100000000000000000001000000000000000100010000000000000001000000010000000000000000000100000000000100000000000000000001000000000001000100000000000000010001000000, 0x2020000000202000202000000020202020200000002000000020000000202000002000000020200000000000002000202020000000200000002000000020202020200000002020002020000000202020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020200000000020000000200000002020202000000000200000002000000020200000200000000020002000000000200020002000000020000000000000002000202020000000202000202000000020002000200000002000000000000000200020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020000020000000202000000000000020002020200000002000000020000000202020202000000020200020200000002020200020000000200000000000000020002000200000002020002000000000200020202000000020000000200000002020202000000000200000002000000020202020000000002000000020000000202000002000000000200020000000002000200020000000200000000000000020002020200000002020002020000000200020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020), (false, 0x100000010010000000000001000000110100000000110000100000000000000010000000001100000000000000010000010000000101000010000010000100001000000100000000000000110000001101000000001000000000000000000000100000010011000000000000000100000100000001000000000000100000000000000000001000000000000100010001000000000110000010000010000000001000000100010000000000000000000001000000000100000000000000010000100000010100000000000011000000110100000000100000000000000000000010000001001000000000000000010000010000000100000000000010000000001000000100100000000000010000001101000000001100001000000000000000100000000011000000000000000100000100000001010000100000100001000010000001000000000000001100000011010000000010000000000000000000001000000100110000000000000001000001000000010000000000001000000000000000000010000000000001000100010000000001100000100000100000000010000001000100000000000000000000010000000001000000000000000100001000000101000000000000110000001101000000001000000000000000000000100000010010000000000000000100000100000001000000000000100, 0x2020000000202000202000000020202020200000002000000020000000202000002000000020200000000000002000202020000000200000002000000020202020200000002020002020000000202020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020200000000020000000200000002020202000000000200000002000000020200000200000000020002000000000200020002000000020000000000000002000202020000000202000202000000020002000200000002000000000000000200020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020000020000000202000000000000020002020200000002000000020000000202020202000000020200020200000002020200020000000200000000000000020002000200000002020002000000000200020202000000020000000200000002020202000000000200000002000000020202020000000002000000020000000202000002000000000200020000000002000200020000000200000000000000020002020200000002020002020000000200020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020), (false, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2020000000202000202000200020002000200000002000000020000000202000002000000020200000000020002000200020200000200000002000000020202020200000002020002020000000200020002000000020000000000000002000000020000000202000200000200020002000202000002000000020000000202020200000000020000000200020002000000000000000200000002000000020200000200000000020002000000000200020002020000020000000000000002000202020000000202000202000000020002000200000002000000000000000200000002000000020200020000020002000200020200000200000002000000020202020200000002020002020002000200020002000000020000000200000002020000020000000202000000000200020002000202000002000000020000000202020202000000020200020200000002000200020000000200000000000000020000000200000002020002000002000200020002020000020000000200000002020202000000000200000002000200020000000000000002000000020000000202000002000000000200020000000002000200020200000200000000000000020002020200000002020002020000000200020002000000020000000000000002000000020000000202000200000200020002000202000002000000020000000202020), (true, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2020200000202020202000200020202020202000002000202020002000202000002020000020200000000020002000202020200000200000202000000020202020200000002020202020000000202020002020000020000020000020002000200020200000202000200000200020002020202000002000000020002000202020200020000020002000200020002020202000200000200020002000200020200000200000000020002000000000200020002020000020000020000020002000202020000000202020202000000020002000202000002000002000002000200020002020000020200020000020002000202020200000200000002000200020202020202000002020202020002000202020202020000020002020200020002020000020200000202000000000200020002020202000002000002020000000202020202000000020202020200000002020200020200000200000200000200020002000202000002020002000002000200020202020000020000000200020002020202000200000200020002000200020202020002000002000200020002000202000002000000000200020000000002000200020200000200000200000200020002020200000002020202020000000200020002020000020000020000020002000200020200000202000200000200020002020202000002000000020002000202020), (false, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000, 0x20000000202020202000200020002000200000002000200020002000202000002000000020200000000020002000200020200000200000002000000020202020200000002020202020000000200020002020000020000000000020002000000020000000202000200000200020002000202000002000000020000000200020000000000020002000200020002000000000000000200020002000200020200000200000000020002000000000200020002020000020000000000000002000202020000000202020202000000020002000202000002000000000000000200000002000000020200020000020002000200020200000200000002000000020000000200000002020202020002000200020002000000020002000200020002020000020000000202000000000200020002000202000002000000020000000202020202000000020202020200000002000200020200000200000000000200020000000200000002020002000002000200020002020000020000000200000002000200000000000200020002000200020000000000000002000200020002000202000002000000000200020000000002000200020200000200000000000000020002020200000002020202020000000200020002020000020000000000000002000000020000000202000200000200020002000202000002000000020000000200000), (true, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2020000000202020202000200020202020200000002000200020002000202000002020000020200000000020002000202020200000200020002000000020202020200000002020202020000000202020002020000020000000000020002000200020200000202000200000200020002020202000002000200020002000202020200020000020002000200020002020202000000000200020002000200020200000200000000020002000000000200020002020000020000000000020002000202020000000202020202000000020002000202000002000000000002000200020002020000020200020000020002000202020200000200020002000200020202020200000002020202020002000202020202000000020002000200020002020000020200000202000000000200020002020202000002000200020000000202020202000000020202020200000002020200020200000200000000000200020002000202000002020002000002000200020202020000020002000200020002020202000200000200020002000200020202020000000002000200020002000202000002000000000200020000000002000200020200000200000000000200020002020200000002020202020000000200020002020000020000000000020002000200020200000202000200000200020002020202000002000200020002000202020)] },
  { a := false, r0 := 15, u := [true, true, true, false, false, true], K := 10, warmups := [0x28683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a028222128683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a0282221, 0x2020200000202020202000200020202020202000002000200020002000202020002020000020200020000020002000202020200000200020002000200020202020202000002020202020002000202020202020000020002000200020002020200020200000202000200000200020002020202000002000200020002000202020, 0x2020000000202000202000200020202020200000002000000020002000202020002000000020200020000020002000202020000000200000002000200020202020200000002020002020002000202020202000000020000000200020002020200020000000202000200000200020002020200000002000000020002000202020], levels := [(true, 0x80008000800000000000000080000000800080000000000000008000800000008000000080000000000080000000000080008000000000000000800080000000800080008000000000000000800000008000800000000000000080008000000080000000800000000000800000000000800080000000000000008000800000, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020), (false, 0x400040000000400000000000000040004000400000000000400000000000000000004000000040000000000000000000000000000000000000000000000000004000400000004000000000000000400040004000000000004000000000000000000040000000400000000000000000000000000000000000000000000000000, 0x20000000202000202000000020002000200000002000000020000000202000002000000020200020000000002000200020000000200000002000000020200000200000002020002020000000200020002000000020000000200000002020000020000000202000200000000020002000200000002000000020000000202000), (true, 0x4000000000000000400000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000004000000000000000400000000000000, 0x2020000000202000202000200020202020200000002000000020002000202020002000000020200020000020002000202020000000200000002000200020202020200000002020002020002000202020202000000020000000200020002020200020000000202000200000200020002020200000002000000020002000202020)] },
  { a := false, r0 := 16, u := [true, true, true, false, true, true], K := 10, warmups := [0x28683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a028222128683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a0282221, 0x2020200000202000202000200020202020202000002000000020002000202020002020000020200020000020002000202020200000200000002000200020202020202000002020002020002000202020202020000020000000200020002020200020200000202000200000200020002020202000002000000020002000202020], levels := [(true, 0x10001000100000000000000010000000100010000000000000001000100000001000000010000000000010000000000010001000000000000000100010000000100010001000000000000000100000001000100000000000000010001000000010000000100000000000100000000000100010000000000000001000100000, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000), (false, 0x100010000000000000400000000010401000104000000000104000000000004000001000000000401040000000000000100000400000000010000000000000401000100000000000004000000000104010001040000000001040000000000040000010000000004010400000000000001000004000000000100000000000004, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020), (true, 0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000, 0x2020200000202000202000200020202020202000002000000020002000202020002020000020200020000020002000202020200000200000002000200020202020202000002020002020002000202020202020000020000000200020002020200020200000202000200000200020002020202000002000000020002000202020)] }
]

theorem stratParamTable_ok : stratParamTable.all FParamStratifiedCert.check = true := by decide +kernel

/-- **All 12 parametric-stratified tightenings** are excluded in every column of every nonzero
finite configuration. -/
theorem not_eventually_stratParamTable_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (c : FParamStratifiedCert) (hc : c ∈ stratParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) :=
  not_eventually_fParamStratified_finite hfin hne j c
    (List.all_eq_true.mp stratParamTable_ok c hc) r hr

theorem not_eventually_stratParamTable (c : FParamStratifiedCert) (hc : c ∈ stratParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWord (List.replicate r c.a ++ c.u) :=
  not_eventually_fParamStratified c (List.all_eq_true.mp stratParamTable_ok c hc) r hr

/-! ### Part 3: 21 Length-7 White-Padded Infinite Families (`0^r u`, `|u| = 7`, `r ≥ 8..19`) -/

def len7ParamTable : List FParamStratifiedCert := [
  { a := false, r0 := 8, u := [true, false, false, false, false, true, true], K := 10, warmups := [0x2868b02aa120222820290222a120222ba828a02b2020022220290262a028222b0060302a802022292009802221200222a828a0232020102220280262a028222b2868b02aa120222820290222a120222ba828a02b2020022220290262a028222b0060302a802022292009802221200222a828a0232020102220280262a028222b, 0x2028202a20202028202800222020202a2028202a20200020202800222020202a0020202a002020282008002220200022202820222020002020280022202020282028202a20202028202800222020202a2028202a20200020202800222020202a0020202a00202028200800222020002220282022202000202028002220202028, 0x2028202820202028202000202020202820282028202000202028002020202028002020280020202820080020202000202028202020200020202800202020202820282028202020282020002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028], levels := [(true, 0x8002800200808082808200800080008200828002028000800082008002800082028080020080800280020080008000800082800002800080008200800280008280028002008080828082008000800082008280020280008000820080028000820280800200808002800200800080008000828000028000800082008002800082, 0x2028202820202028202000202020202820282028202000202028002020202028002020280020202820080020202000202028202020200020202800202020202820282028202020282020002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028)] },
  { a := false, r0 := 17, u := [true, false, false, false, true, false, true], K := 9, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a02822212868302aa120302120290022a1282221286820092120102220290062a0282221, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020], levels := [(true, 0x400040000000400040004000400000000000400000004000400040000000000040004000000040004000400040000000000040000000400040004, 0x200000002020000020000000202020002000000020000000200000002020200020000000202000002000000020202000200000002000000020000000202020)] },
  { a := false, r0 := 18, u := [true, false, false, true, false, false, true], K := 9, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a02822212868302aa120302120290022a1282221286820092120102220290062a0282221, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020], levels := [(true, 0x10001000000010001000100010000000000010000000100010001000000000001000100000001000100010001000000000001000000010001000100, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020)] },
  { a := false, r0 := 16, u := [true, false, false, true, false, true, true], K := 9, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a02822212868302aa120302120290022a1282221286820092120102220290062a0282221, 0x20202000002020002020002000202020202020000020000000200020002020202020200000202000202000200020202020202000002000000020002000202020, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020], levels := [(true, 0x40004000000040004000400040000000000040000000400040004000000000004000400000004000400040004000000000004000000040004000400, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020)] },
  { a := false, r0 := 17, u := [true, false, false, true, true, false, true], K := 9, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a02822212868302aa120302120290022a1282221286820092120102220290062a0282221, 0x20200000002020002020002000202020202000000020000000200020002020202020000000202000202000200020202020200000002000000020002000202020, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020], levels := [(true, 0x400040000000400040004000400000000000400000004000400040000000000040004000000040004000400040000000000040000000400040004000, 0x200000002000000020000000200000000000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000)] },
  { a := false, r0 := 10, u := [true, false, false, true, true, true, true], K := 11, warmups := [0x20683028a120202820290022a020222a282820292020002220290022002820230060202a8020202920080022202002222828202120201022202800622028202120281020a120202820280022a0202029002020290020002220290022202802220060202a8020202920080022212002222828202020201022202000622028202120683028a120202820290022a020222a282820292020002220290022002820230060202a8020202920080022202002222828202120201022202800622028202120281020a120202820280022a0202029002020290020002220290022202802220060202a80202029200800222120022228282020202010222020006220282021, 0x20202020202020202020002020202020202020202020002020200020002020000020202000202020200000202020002020202020202000202020002000202020202000202020202020200000202020200020202000200020200000200020002000202020002020202000002020200020202020202020002020200020002020202020202020202020202000202020202020202020202000202020002000202000002020200020202020000020202000202020202020200020202000200020202020200020202020202020000020202020002020200020002020000020002000200020202000202020200000202020002020202020202000202020002000202020, 0x20202000002020202020002000202020202020000020002020200020002020000020200000202000200000200020002020202000002000202020002000202020202000000020202020200000002020200020200000200000200000200020002000202000002020002000002000200020202020000020002020200020002020202020200000202020202000200020202020202000002000202020002000202000002020000020200020000020002000202020200000200020202000200020202020200000002020202020000000202020002020000020000020000020002000200020200000202000200000200020002020202000002000202020002000202020], levels := [(true, 0x800280000000200080022000020020008000800002802000820020002280000002808000200000008002200002002000a0000000028020008200200022002000800200000200200082020000200020000000800002800000800020000280200002808000200000008002200002002000a0000000028020008200200022802000800280000000200080022000020020008000800002802000820020002280000002808000200000008002200002002000a0000000028020008200200022002000800200000200200082020000200020000000800002800000800020000280200002808000200000008002200002002000a0000000028020008200200022802000, 0x20202000002020202020002000202020202020000020002020200020002020000020200000202000200000200020002020202000002000202020002000202020202000000020202020200000002020200020200000200000200000200020002000202000002020002000002000200020202020000020002020200020002020202020200000202020202000200020202020202000002000202020002000202000002020000020200020000020002000202020200000200020202000200020202020200000002020202020000000202020002020000020000020000020002000200020200000202000200000200020002020202000002000202020002000202020)] },
  { a := false, r0 := 9, u := [true, false, true, false, false, true, true], K := 8, warmups := [0xa868b06ba120322b28299062a128222ba868b06ba120322b28299062a128222b, 0x2028202820202028202800202020202820282028202020282028002020202028], levels := [(true, 0x4004440040444004000044004044400040044400404440040000440040444, 0x2028202820202028202800202020202820282028202020282028002020202028)] },
  { a := false, r0 := 16, u := [true, false, true, false, true, true, true], K := 9, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a02822212868302aa120302120290022a1282221286820092120102220290062a0282221, 0x20202000002020002020002000202020202020000020000000200020002020202020200000202000202000200020202020202000002000000020002000202020, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020], levels := [(true, 0x40000040004000004000004000000040400000000040000040000040000000004000004000400000400000400000004040000000004000004000004, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020)] },
  { a := false, r0 := 17, u := [true, false, true, true, false, false, true], K := 10, warmups := [0x28683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a028222128683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a0282221, 0x2020200000202000202000200020202020202000002000000020002000202020002020000020200020000020002000202020200000200000002000200020202020202000002020002020002000202020202020000020000000200020002020200020200000202000200000200020002020202000002000000020002000202020, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020], levels := [(true, 0x100000100000000010100000001000001000001000000000101000000000000000100010000000001000000000100000100000100000000010100000000000001000001000000000101000000010000010000010000000001010000000000000001000100000000010000000001000001000001000000000101000, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020)] },
  { a := false, r0 := 8, u := [true, false, true, true, false, true, true], K := 8, warmups := [0xa868b26ba120322b28299262a128222ba868b26ba120322b28299262a128222b, 0xa028a22aa020222a20288222a020222aa028a22aa020222a20288222a020222a, 0x2028202a2020202a202800222020202a2028202a2020202a202800222020202a, 0x2028202820202028202800202020202820282028202020282028002020202028], levels := [(true, 0x2000a0002080a080800020002080a0802000a0002080a080800020002080a080, 0x2020202000202020202000200020202020202020002020202020002000202020)] },
  { a := false, r0 := 15, u := [true, true, false, false, false, true, true], K := 9, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a02822212868302aa120302120290022a1282221286820092120102220290062a0282221, 0x20200000002020002020002000202020202000000020000000200020002020202020000000202000202000200020202020200000002000000020002000202020], levels := [(true, 0x4400000400040000440000044000000444000000400400004400000440000000440000040004000044000004400000044400000040040000440000044, 0x20200000002020002020002000202020202000000020000000200020002020202020000000202000202000200020202020200000002000000020002000202020)] },
  { a := false, r0 := 14, u := [true, true, false, false, true, false, true], K := 10, warmups := [0x28683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a028222128683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a0282221, 0x2020200000202020202000200020202020202000002000200020002000202020002020000020200020000020002000202020200000200020002000200020202020202000002020202020002000202020202020000020002000200020002020200020200000202000200000200020002020202000002000200020002000202020, 0x2020000000202000202000200020202020200000002000000020002000202020002000000020200020000020002000202020000000200000002000200020202020200000002020002020002000202020202000000020000000200020002020200020000000202000200000200020002020200000002000000020002000202020], levels := [(true, 0x8002000000000000800200008000000082020000800002008002000080000000800000000200000080020000800000008202000080000200800200008000000080020000000000008002000080000000820200008000020080020000800000008000000002000000800200008000000082020000800002008002000080, 0x2020000000202000202000200020202020200000002000000020002000202020002000000020200020000020002000202020000000200000002000200020202020200000002020002020002000202020202000000020000000200020002020200020000000202000200000200020002020200000002000000020002000202020)] },
  { a := false, r0 := 13, u := [true, true, false, true, false, false, true], K := 10, warmups := [0x28683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a028222128683028a120202020210022a1202221282820092020002220290062a02822210060302a802020212009002021200220282820012020102220280062a0282221, 0x2020202000202020202000200020202020202000002000202020002000202020002020200020202020000020002000202020200000200020202000200020202020202020002020202020002000202020202020000020002020200020002020200020202000202020200000200020002020202000002000202020002000202020, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020], levels := [(true, 0x400000000000000040000000400000004000000040000000400000004000000040000000000000004000000040000000400000004000000040000000400000004000000000000000400000004000000040000000400000004000000040000000400000000000000040000000400000004000000040000000400000004000, 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000)] },
  { a := false, r0 := 11, u := [true, true, false, true, false, true, true], K := 8, warmups := [0xa868306ba120322b28291062a128222ba868306ba120322b28291062a128222b, 0x2028202820202028202800202020202820282028202020282028002020202028], levels := [(true, 0x2202a0822280a080820220802080a0802202a0822280a080820220802080a080, 0x2020200000202020202000200020202020202000002020202020002000202020)] },
  { a := false, r0 := 18, u := [true, true, false, true, true, false, true], K := 11, warmups := [0x20603008a12020002021002080202220282020092020002220290020002820010060200a8020200120000020002002202820200100201022202800600028202120201000a12020202020000080202021002020090020002200290020002802200060200a8020200120000020012002202820200000201022202000600028202120603008a12020002021002080202220282020092020002220290020002820010060200a8020200120000020002002202820200100201022202800600028202120201000a12020202020000080202021002020090020002200290020002802200060200a80202001200000200120022028202000002010222020006000282021, 0x20200000002020002020000000202020202000000020000000200000002020000020000000202000200000000020002020200000002000000020000000202020202000000020200020200000002020200020000000200000000000000020002000200000002020002000000000200020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202000002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020], levels := [(true, 0x100000000000000010000000100000001000000000000000100000001000000010000000000000001000000010000000100000001000000010000000100000001000000000000000100000000000000000000000000000001000000010000000100000000000000010000000100000001000000010000000100000001000000010000000000000001000000010000000100000000000000010000000100000001000000000000000100000001000000010000000100000001000000010000000100000000000000010000000000000000000000000000000100000001000000010000000000000001000000010000000100000001000000010000000100, 0x20200000002020002020000000202020202000000020000000200000002020000020000000202000200000000020002020200000002000000020000000202020202000000020200020200000002020200020000000200000000000000020002000200000002020002000000000200020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202000002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020002000000020000000000000002000200020000000202000200000000020002020200000002000000020000000202020)] },
  { a := false, r0 := 9, u := [true, true, false, true, true, true, true], K := 8, warmups := [0xa868b06ba120322b28299062a128222ba868b06ba120322b28299062a128222b, 0x2028202820202028202800202020202820282028202020282028002020202028], levels := [(true, 0x4440044444040404444004040404040444400444440404044440040404040404, 0x2028202820202028202800202020202820282028202020282028002020202028)] },
  { a := false, r0 := 19, u := [true, true, true, false, false, true, true], K := 11, warmups := [0x20603008a12020002021002080202220282020092020002220290020002820010060200a8020200120000020002002202820200100201022202800600028202120201000a12020202020000080202021002020090020002200290020002802200060200a8020200120000020012002202820200000201022202000600028202120603008a12020002021002080202220282020092020002220290020002820010060200a8020200120000020002002202820200100201022202800600028202120201000a12020202020000080202021002020090020002200290020002802200060200a80202001200000200120022028202000002010222020006000282021, 0x200000002000000020000000200000002000000020000000200000002000000020000000200000000000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000000000000020000000200000002000000000000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000000000002000000020000000200000000000000020000000200000002000000020000000200000, 0x200000002000000020000000000000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000002000000020000000200000000000000000000000200000000000000020000000000000002000000000000000200000000000000020000000200000002000000020000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000000000000200000000000000020000000000000002000000020000000200000, 0x200000002000000000000000000000000000000020000000200000000000000020000000200000000000000020000000000000002000000020000000200000002000000020000000000000000000000000000000200000000000000000000000000000002000000000000000200000000000000020000000200000002000000020000000200000000000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000], levels := [(true, 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000, 0x200000002000000000000000000000000000000020000000200000000000000020000000200000000000000020000000000000002000000020000000200000002000000020000000000000000000000000000000200000000000000000000000000000002000000000000000200000000000000020000000200000002000000020000000200000000000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000)] },
  { a := false, r0 := 17, u := [true, true, true, false, true, false, true], K := 9, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a02822212868302aa120302120290022a1282221286820092120102220290062a0282221, 0x20200000002020002020002000202020202000000020000000200020002020202020000000202000202000200020202020200000002000000020002000202020, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020], levels := [(true, 0x10100000000000001010000000100000100000000010000010100000001000001010000000000000101000000010000010000000001000001010000000100000, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020)] },
  { a := false, r0 := 15, u := [true, true, true, false, true, true, true], K := 9, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a02822212868302aa120302120290022a1282221286820092120102220290062a0282221, 0x20202000002020202020002000202020202020000020002000200020002020202020200000202020202000200020202020202000002000200020002000202020, 0x20200000002020002020002000202020202000000020000000200020002020202020000000202000202000200020202020200000002000000020002000202020, 0x200000002020000020000000202000002000000020000000200000002020000020000000202000002000000020200000200000002000000020000000202000], levels := [(true, 0x80800000000000008080000000800000800000000080000080800000008000008080000000000000808000000080000080000000008000008080000000800000, 0x200000002020000020000000202000002000000020000000200000002020000020000000202000002000000020200000200000002000000020000000202000)] },
  { a := false, r0 := 16, u := [true, true, true, true, false, false, true], K := 9, warmups := [0x2868302aa120302120290022a1282221286820092120102220290062a02822212868302aa120302120290022a1282221286820092120102220290062a0282221, 0x20200000002020002020002000202020202000000020000000200020002020202020000000202000202000200020202020200000002000000020002000202020, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020], levels := [(true, 0x4040000000000000404000004000000000400000400000004040000040000000404000000000000040400000400000000040000040000000404000004000000, 0x20200000002020002020000000202020202000000020000000200000002020202020000000202000202000000020202020200000002000000020000000202020)] },
  { a := false, r0 := 8, u := [true, true, true, true, false, true, true], K := 8, warmups := [0xa868b26ba120322b28299262a128222ba868b26ba120322b28299262a128222b, 0x2028202a2020202a202800222020202a2028202a2020202a202800222020202a, 0x2028202820202028202800202020202820282028202020282028002020202028], levels := [(true, 0x2282a0800280808082822080028080802282a080028080808282208002808080, 0x2028202820202028202800202020202820282028202020282028002020202028)] }
]

theorem len7ParamTable_ok : len7ParamTable.all FParamStratifiedCert.check = true := by decide +kernel

/-- **All 21 length-7 white-padded infinite families** are excluded in every column of every
nonzero finite configuration (lowering `paddingThreshold 7 > 2^280` / `81` down to `8..19`). -/
theorem not_eventually_len7ParamTable_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (c : FParamStratifiedCert) (hc : c ∈ len7ParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) :=
  not_eventually_fParamStratified_finite hfin hne j c
    (List.all_eq_true.mp len7ParamTable_ok c hc) r hr

theorem not_eventually_len7ParamTable (c : FParamStratifiedCert) (hc : c ∈ len7ParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWord (List.replicate r c.a ++ c.u) :=
  not_eventually_fParamStratified c (List.all_eq_true.mp len7ParamTable_ok c hc) r hr

/-! ### Part 4: Highlighted Pure-Black-Block and Short-Tail Corollaries -/

/-- **Pure-black-block tightening (`0^r 1^5`, `17 → 8`):** excluded for all `r ≥ 8`
in every column of every nonzero finite configuration. -/
theorem not_eventually_zeros_11111_ge8_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 8 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r false ++ [true, true, true, true, true]) :=
  not_eventually_stratParamTable_finite hfin hne j (stratParamTable[0]) (by simp [stratParamTable]) r hr

/-- **Pure-black-block tightening (`0^r 1^6`, `17 → 14`):** excluded for all `r ≥ 14` in every
column of every nonzero finite configuration. -/
theorem not_eventually_zeros_111111_ge14_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 14 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r false ++ [true, true, true, true, true, true]) :=
  not_eventually_stratParamTable_finite hfin hne j (stratParamTable[1]) (by simp [stratParamTable]) r hr

/-- **Pure-black-block tightening (`0^r 1^8`, `17 → 16`):** excluded for all `r ≥ 16` in every
column of every nonzero finite configuration. -/
theorem not_eventually_zeros_11111111_ge16_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 16 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r false ++ [true, true, true, true, true, true, true, true]) :=
  not_eventually_stratParamTable_finite hfin hne j (stratParamTable[2]) (by simp [stratParamTable]) r hr

/-- **Short-tail tightening (`0^r 10001`, `69 → 10`):** excluded for all `r ≥ 10` in every column
of every nonzero finite configuration. -/
theorem not_eventually_zeros_10001_ge10_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 10 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r false ++ [true, false, false, false, true]) :=
  not_eventually_stratParamTable_finite hfin hne j (stratParamTable[3]) (by simp [stratParamTable]) r hr


end Ruliology.CellularAutomata.Rule30StratifiedStripCertificates
