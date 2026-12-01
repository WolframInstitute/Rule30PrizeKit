module

public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30BlackRuns
public import Ruliology.CellularAutomata.Rule30WhiteEndNine
public import Ruliology.CellularAutomata.Rule30ParametricStripCertificates

/-!
# Uniform black-run exclusions for length at most eight, and sharper length-7/8 tables

This module improves `Rule30BlackRuns.no_black_run_ge18_len_le8` in two directions:
1. The uniform threshold drops from `r ≥ 18` to `r ≥ 16` for every nonempty
   block `u` with `1 ≤ |u| ≤ 8` that starts white (`no_black_run_ge16_len_le8_leftmost` /
   `_finite` / `_seed`), with no restriction on the last bit of `u`.
2. The domain extends from the single-seed center to every column of every configuration with a
   leftmost black cell (hence every nonzero finite configuration).

It also records the complete length-8 black-padded table (`black8ParamTable`, `64/64`), including
three sub-`nine_black` certificates at `r ≥ 8`, the complete length-7 black-padded table
(`black7ParamTable`, `32/32`), and the white-padded tightening `0^r 1101001` at `r ≥ 10`
(`cert_0r_1101001`).

Strip encodings `EventuallyWordAt` / `EncAt` match `Rule30ParametricStripCertificates`; the bit-set
machinery `bm` / `fimage` / `fullSet` follows `Rule30WhiteEndNine` and `Rule30StripCertificates`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BlackRunsLe8

open Rule30Jen Rule30Prize Rule30Realization Rule30PeriodTwoSideways
open Rule30FiniteConfigs Rule30FiniteMaskedJen Rule30StripCertificates
-- Kit ties: `Rule30BlackRuns`, `Rule30WhiteEndNine`, and
-- `Rule30ParametricStripCertificates` are imported; strip encodings are identified
-- with the parametric kit module below without opening their namespaces (name clash).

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

/-! ### Bit-parallel helpers -/

def subMask (A B : Nat) : Bool := decide (A &&& B = A)

theorem subMask_mem {A B r : Nat} (hsub : subMask A B = true) (hA : A.testBit r = true) :
    B.testBit r = true := by
  have heq : A &&& B = A := of_decide_eq_true hsub
  have hbit := congrArg (fun n : Nat => n.testBit r) heq
  rw [Nat.testBit_and, hA, Bool.true_and] at hbit
  exact hbit

def fApplyWord (K : Nat) : List Bool → Nat → Nat
  | [], S => S
  | a :: w, S => fApplyWord K w (fimage K a S)

def fIterN (K : Nat) (a : Bool) : Nat → Nat → Nat
  | 0, S => S
  | n + 1, S => fIterN K a n (fimage K a S)

def oddMask (K : Nat) : Nat := bm 0 K
def evenMask (K : Nat) : Nat := fullSet K ^^^ bm 0 K
def allBit0False (K S : Nat) : Bool := decide (S &&& oddMask K = 0)
def allBit0True (K S : Nat) : Bool := decide (S &&& evenMask K = 0)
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

def checkWhiteSteps (K : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, S => constBit0 K S && checkWhiteSteps K n (fimage K false S)

theorem checkWhiteSteps_ok (K : Nat) :
    ∀ (n S s : Nat), checkWhiteSteps K n S = true → s < n →
      constBit0 K (fIterN K false s S) = true
  | 0, _, _, _, hs => absurd hs (Nat.not_lt_zero _)
  | n + 1, S, 0, hc, _ => by
    unfold checkWhiteSteps at hc; rw [Bool.and_eq_true] at hc; exact hc.1
  | n + 1, S, s + 1, hc, hs => by
    unfold checkWhiteSteps at hc; rw [Bool.and_eq_true] at hc
    exact checkWhiteSteps_ok K n (fimage K false S) s hc.2 (by omega)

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
    unfold checkWordConst at hc; rw [Bool.and_eq_true] at hc; simpa [fApplyWord] using hc.1
  | b :: w, S, s + 1, hc, hs, hb => by
    unfold checkWordConst at hc; rw [Bool.and_eq_true] at hc
    have hih := checkWordConst_ok K w (fimage K b S) s hc.2 (by simp at hs; omega) (by simpa using hb)
    simpa [List.take_succ_cons, fApplyWord] using hih

def runWarmups (K : Nat) (a : Bool) (r0 : Nat) (u : List Bool) : List Nat → Nat → Option Nat
  | [], S => some S
  | W :: Ws, S =>
    if subMask (fIterN K a r0 S) W && subMask (fimage K a W) W then
      runWarmups K a r0 u Ws (fApplyWord K u W)
    else
      none

theorem encAt_runWarmups {x : Int → Bool} {K : Nat} {j : Int} (a : Bool) (r0 : Nat) (u : List Bool)
    {r : Nat} (hr : r0 ≤ r) :
    ∀ (Ws : List Nat) (t r_st S Sinv : Nat),
      runWarmups K a r0 u Ws S = some Sinv →
      EncAt x K t j r_st → S.testBit r_st = true →
      (∀ m s, m < Ws.length → s < r + u.length →
        evol x (t + m * (r + u.length) + s) j = (List.replicate r a ++ u).getD s false) →
      ∃ r', EncAt x K (t + Ws.length * (r + u.length)) j r' ∧ Sinv.testBit r' = true
  | [], t, r_st, S, Sinv, hrun, he, hS, _ => by
    unfold runWarmups at hrun; injection hrun with hEq; subst hEq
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
      exact ⟨n0, fun n hn => by have := hle n0 n hn; omega⟩
    | succ v ih =>
      rintro ⟨n0, hn0⟩
      by_cases hdrop : ∃ n, n0 ≤ n ∧ f n ≤ v
      · obtain ⟨n1, _, hn1⟩ := hdrop; exact ih ⟨n1, hn1⟩
      · exact ⟨n0, fun n hn => by
          have := hle n0 n hn
          have : ¬ f n ≤ v := fun hle' => hdrop ⟨n, hn, hle'⟩
          omega⟩
  exact hex (f 0) ⟨0, Nat.le_refl _⟩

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

/-! ### Part 2: Cyclic Rotation of `EventuallyWordAt` for Trailing Black Bits -/

theorem getD_append_right_eq (a b : List Bool) (i : Nat) :
    (a ++ b).getD (a.length + i) false = b.getD i false := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons]
    rw [show xs.length + 1 + i = (xs.length + i) + 1 by omega]
    exact ih

theorem getD_append_left_eq (a b : List Bool) (i : Nat) (hi : i < a.length) :
    (a ++ b).getD i false = a.getD i false := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, List.length_cons] at hi ⊢
      exact ih i (by omega)

/-- Shifting `T` forward by `w.length` rotates the last bit `b` of `w ++ [b]` to the front. -/
theorem eventuallyWordAt_rotate_last {x : Int → Bool} {j : Int} {w : List Bool} {b : Bool}
    (hew : EventuallyWordAt x j (w ++ [b])) :
    EventuallyWordAt x j (b :: w) := by
  obtain ⟨T, hT⟩ := hew
  refine ⟨T + w.length, fun t ht => ?_⟩
  have hlen1 : (w ++ [b]).length = w.length + 1 := by simp
  have hlen2 : (b :: w).length = w.length + 1 := by simp
  have hpos : 0 < w.length + 1 := by omega
  have htT : T ≤ t := by omega
  rw [hT t htT, hlen1, hlen2]
  have hrel : (t - T) % (w.length + 1) =
      ((t - (T + w.length)) % (w.length + 1) + w.length) % (w.length + 1) := by
    have h1 : t - T = (t - (T + w.length)) + w.length := by omega
    rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show w.length < w.length + 1 by omega)]
  rw [hrel]
  have hm : (t - (T + w.length)) % (w.length + 1) < w.length + 1 := Nat.mod_lt _ hpos
  generalize (t - (T + w.length)) % (w.length + 1) = m at hm ⊢
  cases m with
  | zero =>
    have : (0 + w.length) % (w.length + 1) = w.length := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [this]
    have hg := getD_append_right_eq w [b] 0
    rw [Nat.add_zero] at hg
    rw [hg]; rfl
  | succ k =>
    have hk : k < w.length := by omega
    have : (k + 1 + w.length) % (w.length + 1) = k := by
      rw [show k + 1 + w.length = k + (w.length + 1) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [this, getD_append_left_eq w [b] k hk]
    rfl

private theorem list_split_last_of_getLast :
    ∀ (u : List Bool) (b : Bool), u.getLast? = some b →
      ∃ v : List Bool, u = v ++ [b] ∧ v.length + 1 = u.length
  | [], _, h => by simp at h
  | [x], b, h => by
    simp at h; subst h; exact ⟨[], rfl, rfl⟩
  | x :: y :: rest, b, h => by
    have h' : (y :: rest).getLast? = some b := by simpa using h
    obtain ⟨v, hv, hlen⟩ := list_split_last_of_getLast (y :: rest) b h'
    exact ⟨x :: v, by rw [hv]; rfl, by simp only [List.length_cons] at hlen ⊢; omega⟩

theorem eventuallyWordAt_shift_trailing_true {x : Int → Bool} {j : Int} {r : Nat} {v : List Bool}
    (hew : EventuallyWordAt x j (List.replicate r true ++ (v ++ [true]))) :
    EventuallyWordAt x j (List.replicate (r + 1) true ++ v) := by
  have heq : List.replicate r true ++ (v ++ [true]) = (List.replicate r true ++ v) ++ [true] := by
    rw [List.append_assoc]
  rw [heq] at hew
  have hrot := eventuallyWordAt_rotate_last hew
  simpa [List.replicate_succ] using hrot

/-! ### Part 3: Complete 64/64 Sharper Length-8 Black-Padded Table (`black8ParamTable`) -/

def black8ParamTable : List FParamStratifiedCert := [
  { a := true, r0 := 9, u := [false, false, false, false, false, false, false, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0x2022222220222222, 0x4444444444444444)] },
  { a := true, r0 := 8, u := [false, false, false, false, false, false, true, false], K := 7, warmups := [0x46464446460444464646444646044446], levels := [(true, 0x40c040c8804040c840c040c8804040c8, 0x44440444440404444444044444040444)] },
  { a := true, r0 := 9, u := [false, false, false, false, false, true, false, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0x949184909491849, 0x4444444444444444)] },
  { a := true, r0 := 9, u := [false, false, false, false, false, true, true, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0xa2a822a0a2a822a, 0x4444444444444444)] },
  { a := true, r0 := 16, u := [false, false, false, false, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8808800888008000080880008000800088088008880080000808800080008000, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 8, u := [false, false, false, false, true, false, true, false], K := 6, warmups := [0x4646444646464446], levels := [(true, 0xd9c158c1d9c158c1, 0x4444444444444444)] },
  { a := true, r0 := 16, u := [false, false, false, false, true, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2220022022000200202002000200020022200220220002002020020002000200, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 9, u := [false, false, false, false, true, true, true, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0x9989188999891889, 0x4444444444444444)] },
  { a := true, r0 := 16, u := [false, false, false, true, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x848104101081001080910400108000108481041010810010809104001080001, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, false, true, false, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x222802808028008020a8020080200080222802808028008020a802008020008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, false, true, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2022022220200220202002022020002020220222202002202020020220200020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 9, u := [false, false, false, true, false, true, true, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0xd9c85888d9c85888, 0x4444444444444444)] },
  { a := true, r0 := 9, u := [false, false, false, true, true, false, false, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0xa82aa22aa82aa22a, 0x4444444444444444)] },
  { a := true, r0 := 9, u := [false, false, false, true, true, false, true, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0xd1c958c9d1c958c9, 0x4444444444444444)] },
  { a := true, r0 := 15, u := [false, false, false, true, true, true, false, false], K := 8, warmups := [0x4400044044000444440004000400044444000440440004444400040004000444, 0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2220020220020202222002022002020022200202200202022220020220020200, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 15, u := [false, false, false, true, true, true, true, false], K := 9, warmups := [0x44000440440004444400040004000444040004404000040444000400040004444400044044000444440004000400044404000440400004044400040004000444, 0x4000440040004440400040004000440040004400000040404000400040004400400044004000444040004000400044004000440000004040400040004000440], levels := [(true, 0x88800808000808088880080080080800088008008008000888800800800008008880080800080808888008008008080008800800800800088880080080000800, 0x4000440040004440400040004000440040004400000040404000400040004400400044004000444040004000400044004000440000004040400040004000440)] },
  { a := true, r0 := 16, u := [false, false, true, false, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2020200000202020202000200020202020202000002020202020002000202020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 15, u := [false, false, true, false, false, false, true, false], K := 10, warmups := [0x4400044044000444440004000400044004000440400004044400040004000444440004404400044404000400000004040400044040000404440004000400044444000440440004444400040004000440040004404000040444000400040004444400044044000444040004000000040404000440400004044400040004000444, 0x400044004000404040004000400040004000440000004040400040004000400040004400400040404000400000004000400044000000404040004000400040004000440040004040400040004000400040004400000040404000400040004000400044004000404040004000000040004000440000004040400040004000400, 0x400040000000000000004000400000004000400000000000000040004000400040004000000000000000400000000000000040000000000000004000400040004000400000000000000040004000000040004000000000000000400040004000400040000000000000004000000000000000400000000000000040004000400], levels := [(true, 0x400000000000000000000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000000000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000, 0x400040000000000000004000400000004000400000000000000040004000400040004000000000000000400000000000000040000000000000004000400040004000400000000000000040004000000040004000000000000000400040004000400040000000000000004000000000000000400000000000000040004000400)] },
  { a := true, r0 := 16, u := [false, false, true, false, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x808080000080808080800080008080808080800000808080808000800080808, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, false, false, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x202020000020202020200020002020202020200000202020202000200020202, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, false, true, false, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2220002022000220202002002200022022200020220002202020020022000220, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 14, u := [false, false, true, false, true, false, true, false], K := 8, warmups := [0x4400044044040444440004000404044444000440440404444400040004040444, 0x4400044044000444440004000400044444000440440004444400040004000444], levels := [(true, 0x9881108198001881808118009800188198811081980018818081180098001881, 0x4400044044000444440004000400044444000440440004444400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, false, true, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8808000888008008080880008800800888080008880080080808800088008008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 9, u := [false, false, true, false, true, true, true, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0xd9c95889d9c95889, 0x4444444444444444)] },
  { a := true, r0 := 16, u := [false, false, true, true, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2002220020222002000022002022200020022200202220020000220020222, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, true, false, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8008880080888008000088008088800080088800808880080000880080888, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, true, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x40004101401041000100400140104100400041014010410001004001401041, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, false, true, true, false, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x20002808208028000800200820802800200028082080280008002008208028, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, true, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8000a0008020a020200080008020a0208000a0008020a020200080008020a020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, true, true, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x1000500010405040400010001040504010005000104050404000100010405040, 0x400044004000440040004000400044004000440040004400400040004000440)] },
  { a := true, r0 := 15, u := [false, false, true, true, true, true, false, false], K := 8, warmups := [0x4400044044000444440004000400044444000440440004444400040004000444, 0x400040004000400000004000400040004000400040004000000040004000400], levels := [(true, 0x200020002020202020002000202020202000200020202020200020002020202, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 9, u := [false, false, true, true, true, true, true, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0xc8c84888c8c84888, 0x4444444444444444)] },
  { a := true, r0 := 16, u := [false, true, false, false, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2002200200022002200000020002200220022002000220022000000200022002, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, false, false, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x4008400800084008400000080008400840084008000840084000000800084008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, false, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x840084000400840080000400040084008400840004008400800004000400840, 0x400040004000400040004000400040004000400040004000400040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, false, false, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x220022000200220020000200020022002200220002002200200002000200220, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, false, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8008800880008008000880008000800880088008800080080008800080008008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 14, u := [false, true, false, false, true, false, true, false], K := 8, warmups := [0x4400044044040444440004000404044444000440440404444400040004040444, 0x4400044044000444440004000400044444000440440004444400040004000444], levels := [(true, 0x9881108198001881808118009800188198811081980018818081180098001881, 0x4400044044000444440004000400044444000440440004444400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, false, true, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x220022002000220002002000200022002200220020002200020020002000220, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 12, u := [false, true, false, false, true, true, true, false], K := 9, warmups := [0x44400444440404444440040404040444044004404004040444400404040404444440044444040444444004040404044404400440400404044440040404040444, 0x44400440440404444440040004040444044004404004040444400400040404444440044044040444444004000404044404400440400404044440040004040444], levels := [(true, 0x48c108891908188948c1180099481880588108810148180848c018009940188048c108891908188948c1180099481880588108810148180848c0180099401880, 0x44400440440404444440040004040444044004404004040444400400040404444440044044040444444004000404044404400440400404044440040004040444)] },
  { a := true, r0 := 16, u := [false, true, false, true, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8808800888000008080880008800000888088008880000080808800088000008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, true, false, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x1101100111000001010110001100000111011001110000010101100011000001, 0x400044004000440040004000400044004000440040004400400040004000440)] },
  { a := true, r0 := 16, u := [false, true, false, true, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2220022022000020202002002200002022200220220000202020020022000020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, true, false, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8880088088000080808008008800008088800880880000808080080088000080, 0x400040004000400040004000400040004000400040004000400040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, true, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x848084000480800080800400048080008480840004808000808004000480800, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, true, true, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x222022000220200020200200022020002220220002202000202002000220200, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 12, u := [false, true, false, true, true, true, false, false], K := 10, warmups := [0x4440044444040444440004040404044004400440400404044440040404040444440004444400044404400400000404040440044040040404444004040404044444400444440404444400040404040440044004404004040444400404040404444400044444000444044004000004040404400440400404044440040404040444, 0x4400044044040444440004000404044004000440400404044440040004040444440004404400044404000400000404040400044040040404444004000404044444000440440404444400040004040440040004404004040444400400040404444400044044000444040004000004040404000440400404044440040004040444, 0x4400044044040444040004000400044004000440400404040440040004000444440004404400044404000400000004040400044040040404044004000400044444000440440404440400040004000440040004404004040404400400040004444400044044000444040004000000040404000440400404040440040004000444, 0x400044004000444040004000400044004000440000004040400040004000444040004400400044404000400000004040400044000000404040004000400044404000440040004440400040004000440040004400000040404000400040004440400044004000444040004000000040404000440000004040400040004000444], levels := [(true, 0x2002200200022000202000000022200020022002002000002020000200220000002220000002200020000002002000002002000200200000202000020022000020022002000220002020000000222000200220020020000020200002002200000022200000022000200000020020000020020002002000002020000200220000, 0x400044004000444040004000400044004000440000004040400040004000444040004400400044404000400000004040400044000000404040004000400044404000440040004440400040004000440040004400000040404000400040004440400044004000444040004000000040404000440000004040400040004000444)] },
  { a := true, r0 := 9, u := [false, true, false, true, true, true, true, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0xc9c94889c9c94889, 0x4444444444444444)] },
  { a := true, r0 := 9, u := [false, true, true, false, false, false, false, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0xa82aa22aa82aa22a, 0x4444444444444444)] },
  { a := true, r0 := 8, u := [false, true, true, false, false, false, true, false], K := 7, warmups := [0x46464446460444464646444646044446], levels := [(true, 0x50c158c9904048c950c158c9904048c9, 0x44444444440444444444444444044444)] },
  { a := true, r0 := 13, u := [false, true, true, false, false, true, false, false], K := 8, warmups := [0x4440044044040444444004000404044444400440440404444440040004040444], levels := [(true, 0x808084101080849080900480108084908080841010808490809004801080849, 0x4440044044040444444004000404044444400440440404444440040004040444)] },
  { a := true, r0 := 13, u := [false, true, true, false, false, true, true, false], K := 8, warmups := [0x4440044044040444444004000404044444400440440404444440040004040444], levels := [(true, 0x20202280802022a020a00220802022a020202280802022a020a00220802022a, 0x4440044044040444444004000404044444400440440404444440040004040444)] },
  { a := true, r0 := 16, u := [false, true, true, false, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2200000022000200200002002200020022000000220002002000020022000200, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 13, u := [false, true, true, false, true, false, true, false], K := 8, warmups := [0x4440044044040444444004000404044444400440440404444440040004040444, 0x4400044044040444440004000404044444000440440404444400040004040444], levels := [(true, 0x9981108199001880818118009800188099811081990018808181180098001880, 0x4400044044040444440004000404044444000440440404444400040004040444)] },
  { a := true, r0 := 15, u := [false, true, true, false, true, true, false, false], K := 9, warmups := [0x44000440440004444400040004000444040004404000040444000400040004444400044044000444440004000400044404000440400004044400040004000444, 0x4000440040004400400040004000440040004400000040004000400040004400400044004000440040004000400044004000440000004000400040004000440], levels := [(true, 0x8000000880000000800800088008000800000000800000008008000880080000800000088000000080080008800800080000000080000000800800088008000, 0x4000440040004400400040004000440040004400000040004000400040004400400044004000440040004000400044004000440000004000400040004000440)] },
  { a := true, r0 := 9, u := [false, true, true, false, true, true, true, false], K := 6, warmups := [0x4444444444444444], levels := [(true, 0xd9c95889d9c95889, 0x4444444444444444)] },
  { a := true, r0 := 16, u := [false, true, true, true, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x202000202020200000200020202000002020002020202000002000202020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 15, u := [false, true, true, true, false, false, true, false], K := 10, warmups := [0x4400044044000444440004000400044004000440400004044400040004000444440004404400044404000400000004040400044040000404440004000400044444000440440004444400040004000440040004404000040444000400040004444400044044000444040004000000040404000440400004044400040004000444, 0x4400044044000444040004000400044004000440400004040400040004000444440004404400044404000400000004000400044040000404040004000400044444000440440004440400040004000440040004404000040404000400040004444400044044000444040004000000040004000440400004040400040004000444, 0x400044004000440040004000400044004000440000004000400040004000440040004400400044004000400000004000400044000000400040004000400044004000440040004400400040004000440040004400000040004000400040004400400044004000440040004000000040004000440000004000400040004000440, 0x400040000000000000004000400000004000400000000000000040004000400040004000000000000000400000000000000040000000000000004000400040004000400000000000000040004000000040004000000000000000400040004000400040000000000000004000000000000000400000000000000040004000400], levels := [(true, 0x400000000000400000004000000000004000000000004000000000000000400040000000000000000000400000000000400000000000400000000000000000004000000000004000000040000000000040000000000040000000000000004000400000000000000000004000000000004000000000004000, 0x400040000000000000004000400000004000400000000000000040004000400040004000000000000000400000000000000040000000000000004000400040004000400000000000000040004000000040004000000000000000400040004000400040000000000000004000000000000000400000000000000040004000400)] },
  { a := true, r0 := 12, u := [false, true, true, true, false, true, false, false], K := 9, warmups := [0x44400444440404444440040404040444044004404004040444400404040404444440044444040444444004040404044404400440400404044440040404040444, 0x44000440440404444400040004040444040004404004040444000400040404444400044044040444440004000404044404000440400404044400040004040444, 0x44000440440004444400040004000444040004404000040444000400040004444400044044000444440004000400044404000440400004044400040004000444, 0x4000440040004440400040004000444040004400000040404000400040004440400044004000444040004000400044404000440000004040400040004000444], levels := [(true, 0x2000002020200000200020202000002000000000202000002000202020000000200000202020000020002020200000200000000020200000200020202, 0x4000400040000000000040004000400040004000000040000000400040004000400040004000000000004000400040004000400000004000000040004000400)] },
  { a := true, r0 := 15, u := [false, true, true, true, false, true, true, false], K := 8, warmups := [0x4400044044000444440004000400044444000440440004444400040004000444], levels := [(true, 0x404808888048088848c0080880480888404808888048088848c0080880480888, 0x4400044044000444440004000400044444000440440004444400040004000444)] },
  { a := true, r0 := 15, u := [false, true, true, true, true, false, false, false], K := 8, warmups := [0x4400044044000444440004000400044444000440440004444400040004000444], levels := [(true, 0x8808a2202820222028288220282022208808a220282022202828822028202220, 0x4400044044000444440004000400044444000440440004444400040004000444)] },
  { a := true, r0 := 14, u := [false, true, true, true, true, false, true, false], K := 8, warmups := [0x4400044044040444440004000404044444000440440404444400040004040444, 0x4400044044000444440004000400044444000440440004444400040004000444], levels := [(true, 0x110158c0814048c04181184081404880110158c0814048c04181184081404880, 0x4400044044000444440004000400044444000440440004444400040004000444)] },
  { a := true, r0 := 15, u := [false, true, true, true, true, true, false, false], K := 8, warmups := [0x4400044044000444440004000400044444000440440004444400040004000444, 0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x100101001001000110000100100100001001010010010001100001001001, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, true, true, true, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x800808008008000880000800800800008008080080080008800008008008, 0x400044004000444040004000400044404000440040004440400040004000444)] }
]

theorem black8ParamTable_ok : black8ParamTable.all FParamStratifiedCert.check = true := by
  decide +kernel

/-- **All 64 length-8 black-padded infinite families** are excluded in every column of every
configuration with a leftmost black cell. -/
theorem not_eventually_black8ParamTable_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (c : FParamStratifiedCert) (hc : c ∈ black8ParamTable) (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) :=
  not_eventually_fParamStratified_leftmost hlo hzero j c
    (List.all_eq_true.mp black8ParamTable_ok c hc) r hr

theorem not_eventually_black8ParamTable_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (c : FParamStratifiedCert) (hc : c ∈ black8ParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) :=
  not_eventually_fParamStratified_finite hfin hne j c
    (List.all_eq_true.mp black8ParamTable_ok c hc) r hr

theorem not_eventually_black8ParamTable (c : FParamStratifiedCert) (hc : c ∈ black8ParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWord (List.replicate r c.a ++ c.u) :=
  not_eventually_fParamStratified c (List.all_eq_true.mp black8ParamTable_ok c hc) r hr

/-! ### Part 4: Uniform Closure Table for All `1 ≤ |v| ≤ 7` Starting and Ending White (`r ≥ 16`) -/

def blackLe7UniformTable : List FParamStratifiedCert := [
  { a := true, r0 := 16, u := [false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0x8888088888880888, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0x2222022222220222, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xa828a028a828a028, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0x5141504151415041, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0x2022222220222222, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xc0c848c8c0c848c8, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, true, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0x949184909491849, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, true, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xa2a822a0a2a822a, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xa828a028a828a028, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0x5141504151415041, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2020002020000020202000002000002020200020200000202020000020000020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8080008080000080808000008000008080800080800000808080000080000080, 0x400040004000400040004000400040004000400040004000400040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x808080000080800080800000008080008080800000808000808000000080800, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x202020000020200020200000002020002020200000202000202000000020200, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, true, true, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xa82aa22aa82aa22a, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, true, true, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xd1c95889d1c95889, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false, false, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0x2022222220222222, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false, false, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xc0c848c8c0c848c8, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false, true, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0x949184909491849, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false, true, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xa2a822a0a2a822a, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x202000202020200000200020202000002020002020202000002000202020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, false, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xd9c158c1d9c158c1, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, true, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x20200020202020000020002020200000202000202020200000200020202, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, false, true, true, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0x9989188999891889, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, true, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2200000022000200200002002200020022000000220002002000020022000200, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8800000088000800800008008800080088000000880008008000080088000800, 0x400040004000400040004000400040004000400040004000400040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8800000088008000080080008800800088000000880080000800800088008000, 0x400040004000400040004000400040004000400040004000400040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, true, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xd9c85888d9c85888, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, true, true, false, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xa82aa22aa82aa22a, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, true, true, false, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xd1c958c9d1c958c9, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, true, true, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8000000080008000800080008000800080000000800080008000800080008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, true, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2000000020002000200020002000200020000000200020002000200020002, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, false, false, false, false, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xa828a028a828a028, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false, false, false, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0x5141504151415041, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x200020202020202020002020202020002000202020202020200020202020200, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, false, false, false, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x800080808080808080008080808080008000808080808080800080808080800, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, false, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x40104101401001000110400140000100401041014010010001104001400001, 0x400044004000440040004000400044004000440040004400400040004000440)] },
  { a := true, r0 := 16, u := [false, false, false, true, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x20802808208008000880200820000800208028082080080008802008200008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, false, true, true, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xa82aa22aa82aa22a, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, false, true, true, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xd1c95889d1c95889, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, false, true, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2020200000202020202000200020202020202000002020202020002000202020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, false, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x4040400000404040404000400040404040404000004040404040004000404040, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, false, true, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x808080000080808080800080008080808080800000808080808000800080808, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, false, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x202020000020202020200020002020202020200000202020202000200020202, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, false, true, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8808000888008008080880008000800888080008880080080808800080008008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, true, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x1101000111001001010110001000100111010001110010010101100010001001, 0x400044004000440040004000400044004000440040004400400040004000440)] },
  { a := true, r0 := 16, u := [false, false, true, true, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2220002022000220202002000200022022200020220002202020020002000220, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, true, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8880008088000880808008000800088088800080880008808080080008000880, 0x400040004000400040004000400040004000400040004000400040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8000802080008020000080208000802080008020800080200000802080008020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, false, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x1000104010001040000010401000104010001040100010400000104010001040, 0x400044004000440040004000400044004000440040004400400040004000440)] },
  { a := true, r0 := 16, u := [false, true, false, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x200020202000202000002020200020202000202020002020000020202000202, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, false, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x800080808000808000008080800080808000808080008080000080808000808, 0x400040004000400040004000400040004000400040004000400040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2020200020202000002020002020200020202000202020000020200020202, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, true, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8080800080808000008080008080800080808000808080000080800080808, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, true, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x40104000401040000010400040104000401040004010400000104000401040, 0x400044004000440040004000400044004000440040004400400040004000440)] },
  { a := true, r0 := 16, u := [false, true, false, true, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x20802000208020000080200020802000208020002080200000802000208020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, true, false, false, false, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xa82aa22aa82aa22a, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, true, true, false, false, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xd1c958c9d1c958c9, 0x4444044444440444)] },
  { a := true, r0 := 16, u := [false, true, true, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x808080000080800080800000008080008080800000808000808000000080800, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, true, false, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x202020000020200020200000002020002020200000202000202000000020200, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, true, true, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2020002020000020202000002000002020200020200000202020000020000020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, true, true, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8080008080000080808000008000008080800080800000808080000080000080, 0x400040004000400040004000400040004000400040004000400040004000400)] },
  { a := true, r0 := 16, u := [false, true, true, true, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x808000808000008080800000800000808080008080000080808000008000008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, true, true, true, true, false], K := 6, warmups := [0x4444044444440444], levels := [(true, 0xc9c94889c9c94889, 0x4444044444440444)] }
]

theorem blackLe7UniformTable_ok : blackLe7UniformTable.all FParamStratifiedCert.check = true := by
  decide +kernel

private def allBlackLe8Table : List FParamStratifiedCert :=
  blackLe7UniformTable ++ black8ParamTable

private theorem allBlackLe8Table_ok : allBlackLe8Table.all FParamStratifiedCert.check = true := by
  unfold allBlackLe8Table
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨blackLe7UniformTable_ok, black8ParamTable_ok⟩

private def hasBlackLe8Cert (v : List Bool) : Bool :=
  allBlackLe8Table.any (fun c => decide (c.a = true ∧ c.r0 ≤ 16 ∧ c.u = v))

private theorem hasBlackLe8Cert_len1 : hasBlackLe8Cert [false] = true := by decide
private theorem hasBlackLe8Cert_len2 : hasBlackLe8Cert [false, false] = true := by decide
private theorem hasBlackLe8Cert_len3 : ∀ b1 : Bool, hasBlackLe8Cert [false, b1, false] = true := by decide
private theorem hasBlackLe8Cert_len4 : ∀ b1 b2 : Bool,
    hasBlackLe8Cert [false, b1, b2, false] = true := by decide
private theorem hasBlackLe8Cert_len5 : ∀ b1 b2 b3 : Bool,
    hasBlackLe8Cert [false, b1, b2, b3, false] = true := by decide
private theorem hasBlackLe8Cert_len6 : ∀ b1 b2 b3 b4 : Bool,
    hasBlackLe8Cert [false, b1, b2, b3, b4, false] = true := by decide
private theorem hasBlackLe8Cert_len7 : ∀ b1 b2 b3 b4 b5 : Bool,
    hasBlackLe8Cert [false, b1, b2, b3, b4, b5, false] = true := by decide
private theorem hasBlackLe8Cert_len8 : ∀ b1 b2 b3 b4 b5 b6 : Bool,
    hasBlackLe8Cert [false, b1, b2, b3, b4, b5, b6, false] = true := by decide

private theorem hasBlackLe8Cert_of_bounds (v : List Bool) (h1 : 1 ≤ v.length) (h8 : v.length ≤ 8)
    (hfirst : v.head? = some false) (hlast : v.getLast? = some false) :
    hasBlackLe8Cert v = true := by
  rcases v with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at h1
  · simp at hfirst; subst hfirst; exact hasBlackLe8Cert_len1
  · simp at hfirst hlast; subst hfirst; subst hlast; exact hasBlackLe8Cert_len2
  · simp at hfirst hlast; subst hfirst; subst hlast; exact hasBlackLe8Cert_len3 b1
  · simp at hfirst hlast; subst hfirst; subst hlast; exact hasBlackLe8Cert_len4 b1 b2
  · simp at hfirst hlast; subst hfirst; subst hlast; exact hasBlackLe8Cert_len5 b1 b2 b3
  · simp at hfirst hlast; subst hfirst; subst hlast; exact hasBlackLe8Cert_len6 b1 b2 b3 b4
  · simp at hfirst hlast; subst hfirst; subst hlast; exact hasBlackLe8Cert_len7 b1 b2 b3 b4 b5
  · cases rest with
    | nil =>
      simp at hfirst hlast; subst hfirst; subst hlast
      exact hasBlackLe8Cert_len8 b1 b2 b3 b4 b5 b6
    | cons _ _ => simp at h8

private theorem strip_trailing_trues {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int) :
    ∀ (n : Nat) (u : List Bool) (r : Nat),
      u.length = n → 1 ≤ u.length → u.length ≤ 8 →
      u.head? = some false → 16 ≤ r →
      ¬ EventuallyWordAt x j (List.replicate r true ++ u)
  | 0, u, _, hlen, h1, _, _, _ => by omega
  | n + 1, u, r, hlen, h1, h8, hfirst, hr => by
    intro hew
    cases hlast : u.getLast? with
    | none =>
      have : u = [] := List.getLast?_eq_none_iff.mp hlast
      subst this; simp at h1
    | some b =>
      cases b with
      | false =>
        have hcov := hasBlackLe8Cert_of_bounds u h1 h8 hfirst hlast
        unfold hasBlackLe8Cert at hcov
        rw [List.any_eq_true] at hcov
        obtain ⟨c, hcMem, hcProp⟩ := hcov
        have ⟨ha, hr0, hu⟩ := of_decide_eq_true hcProp
        have h := not_eventually_fParamStratified_leftmost hlo hzero j c
          (List.all_eq_true.mp allBlackLe8Table_ok c hcMem) r (by omega)
        rw [ha, hu] at h
        exact h hew
      | true =>
        obtain ⟨v, heq, hvlen⟩ := list_split_last_of_getLast u true hlast
        have hv_len : v.length = n := by omega
        have hv_first : v.head? = some false := by
          cases hv : v with
          | nil =>
            rw [hv] at heq; simp at heq
            rw [heq] at hfirst; simp at hfirst
          | cons hd tl =>
            rw [hv] at heq
            rw [heq] at hfirst
            simpa using hfirst
        have hv_pos : 1 ≤ v.length := by
          cases hv : v with
          | nil => rw [hv] at hv_first; simp at hv_first
          | cons _ _ => simp
        rw [heq] at hew
        have hew' := eventuallyWordAt_shift_trailing_true hew
        exact strip_trailing_trues hlo hzero j n v (r + 1)
          hv_len hv_pos (by omega) hv_first (by omega) hew'

/-- **Main Uniform Theorem (`1^r u`, `1 ≤ |u| ≤ 8`, `r ≥ 16`, every left-finite configuration):**
strictly lowers `Rule30BlackRuns.no_black_run_ge18_len_le8` from `r ≥ 18` to `r ≥ 16` across ALL
nonempty blocks `u` of length at most `8` starting white, and generalizes from the single seed to
every column of every configuration with a leftmost black cell. -/
theorem no_black_run_ge16_len_le8_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (u : List Bool) (h1 : 1 ≤ u.length) (h8 : u.length ≤ 8)
    (hfirst : u.head? = some false) (r : Nat) (hr : 16 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r true ++ u) :=
  strip_trailing_trues hlo hzero j u.length u r rfl h1 h8 hfirst hr

/-- **Main Uniform Theorem (`1^r u`, `1 ≤ |u| ≤ 8`, `r ≥ 16`, every nonzero finite config).** -/
theorem no_black_run_ge16_len_le8_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int)
    (u : List Bool) (h1 : 1 ≤ u.length) (h8 : u.length ≤ 8)
    (hfirst : u.head? = some false) (r : Nat) (hr : 16 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r true ++ u) := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne
  exact no_black_run_ge16_len_le8_leftmost hlo hzero j u h1 h8 hfirst r hr

/-- **Main Uniform Theorem (`1^r u`, `1 ≤ |u| ≤ 8`, `r ≥ 16`, single-seed center column).** -/
theorem no_black_run_ge16_len_le8_seed (u : List Bool) (h1 : 1 ≤ u.length) (h8 : u.length ≤ 8)
    (hfirst : u.head? = some false) (r : Nat) (hr : 16 ≤ r) :
    ¬ EventuallyWord (List.replicate r true ++ u) := by
  intro hew
  have hlo : seed0 0 = true := rfl
  have hzero : ∀ p, p < 0 → seed0 p = false := fun p hp => by
    unfold seed0; simp [show p ≠ 0 by omega]
  exact no_black_run_ge16_len_le8_leftmost hlo hzero 0 u h1 h8 hfirst r hr
    ((eventuallyWordAt_seed0_iff _).2 hew)

/-! ### Part 5: Sub-9-Black-Shield Length-8 Corollaries (`r ≥ 8`) -/

theorem not_eventually_ones_00000010_ge8_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 8 ≤ r) :
    ¬ EventuallyWordAt x j
      (List.replicate r true ++ [false, false, false, false, false, false, true, false]) :=
  not_eventually_black8ParamTable_finite hfin hne j (black8ParamTable[1])
    (by simp [black8ParamTable]) r hr

theorem not_eventually_ones_00001010_ge8_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 8 ≤ r) :
    ¬ EventuallyWordAt x j
      (List.replicate r true ++ [false, false, false, false, true, false, true, false]) :=
  not_eventually_black8ParamTable_finite hfin hne j (black8ParamTable[5])
    (by simp [black8ParamTable]) r hr

theorem not_eventually_ones_01100010_ge8_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 8 ≤ r) :
    ¬ EventuallyWordAt x j
      (List.replicate r true ++ [false, true, true, false, false, false, true, false]) :=
  not_eventually_black8ParamTable_finite hfin hne j (black8ParamTable[49])
    (by simp [black8ParamTable]) r hr


/-! ### Length-7 black-padded table and `0^r 1101001` tightening -/

def black7ParamTable : List FParamStratifiedCert := [
  { a := true, r0 := 9, u := [false, false, false, false, false, false, false], K := 7, warmups := [0x44444444440444444444444444044444], levels := [(true, 0xa028a02880202028a028a02880202028, 0x44444444440444444444444444044444)] },
  { a := true, r0 := 8, u := [false, false, false, false, false, true, false], K := 7, warmups := [0x46464446460444464646444646044446], levels := [(true, 0x50415041104040415041504110404041, 0x44444444440444444444444444044444)] },
  { a := true, r0 := 16, u := [false, false, false, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x200020202020202020002020202020002000202020202020200020202020200, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 15, u := [false, false, false, false, true, true, false], K := 9, warmups := [0x44000440440004444400040004000444040004404000040444000400040004444400044044000444440004000400044404000440400004044400040004000444, 0x4000440040004440400040004000440040004400000040404000400040004400400044004000444040004000400044004000440000004040400040004000440], levels := [(true, 0x8000808080808080800080808080800080008000008000808000808080008000800080808080808080008080808080008000800000800080800080808000800, 0x4000440040004440400040004000440040004400000040404000400040004400400044004000444040004000400044004000440000004040400040004000440)] },
  { a := true, r0 := 16, u := [false, false, false, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x40104101401001000110400140000100401041014010010001104001400001, 0x400044004000440040004000400044004000440040004400400040004000440)] },
  { a := true, r0 := 16, u := [false, false, false, true, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x20802808208008000880200820000800208028082080080008802008200008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 9, u := [false, false, false, true, true, false, false], K := 7, warmups := [0x44444444440444444444444444044444], levels := [(true, 0xa82aa22aa802a228a82aa22aa802a228, 0x44444444440444444444444444044444)] },
  { a := true, r0 := 9, u := [false, false, false, true, true, true, false], K := 7, warmups := [0x44444444440444444444444444044444], levels := [(true, 0x51895889910858815189588991085881, 0x44444444440444444444444444044444)] },
  { a := true, r0 := 16, u := [false, false, true, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2020200000202020202000200020202020202000002020202020002000202020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 15, u := [false, false, true, false, false, true, false], K := 8, warmups := [0x4400044044000444440004000400044444000440440004444400040004000444, 0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x4040400000404040404000400040404040404000004040404040004000404040, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, false, true, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x808080000080808080800080008080808080800000808080808000800080808, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 15, u := [false, false, true, false, true, true, false], K := 8, warmups := [0x4400044044000444440004000400044444000440440004444400040004000444, 0x400044004000440040004000400044004000440040004400400040004000440], levels := [(true, 0x202020000020202020200020002020202020200000202020202000200020202, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, false, true, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8808000888008008080880008000800888080008880080080808800080008008, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 15, u := [false, false, true, true, false, true, false], K := 10, warmups := [0x4400044044000444440004000400044004000440400004044400040004000444440004404400044404000400000004040400044040000404440004000400044444000440440004444400040004000440040004404000040444000400040004444400044044000444040004000000040404000440400004044400040004000444, 0x4400044044000444040004000400044004000440400004040400040004000444440004404400044404000400000004040400044040000404040004000400044444000440440004440400040004000440040004404000040404000400040004444400044044000444040004000000040404000440400004040400040004000444, 0x400044004000444040004000400044004000440000004040400040004000444040004400400044404000400000004040400044000000404040004000400044404000440040004440400040004000440040004400000040404000400040004440400044004000444040004000000040404000440000004040400040004000444], levels := [(true, 0x101000101001001010010001000000110010001010010000101100010000001010000011100000100011000000000001001000101001000010100001000000101010001010010010100100010000001100100010100100001011000100000010100000111000001000110000000000010010001010010000101000010000001, 0x400044004000444040004000400044004000440000004040400040004000444040004400400044404000400000004040400044000000404040004000400044404000440040004440400040004000440040004400000040404000400040004440400044004000444040004000000040404000440000004040400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, true, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2220002022000220202002000200022022200020220002202020020002000220, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, false, true, true, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8880008088000880808008000800088088800080880008808080080008000880, 0x400040004000400040004000400040004000400040004000400040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, false, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8000802080008020000080208000802080008020800080200000802080008020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 15, u := [false, true, false, false, false, true, false], K := 8, warmups := [0x4400044044000444440004000400044444000440440004444400040004000444, 0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x1000104010001040000010401000104010001040100010400000104010001040, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x200020202000202000002020200020202000202020002020000020202000202, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 15, u := [false, true, false, false, true, true, false], K := 8, warmups := [0x4400044044000444440004000400044444000440440004444400040004000444, 0x400044004000440040004000400044004000440040004400400040004000440], levels := [(true, 0x800080808000808000008080800080808000808080008080000080808000808, 0x400044004000440040004000400044004000440040004400400040004000440)] },
  { a := true, r0 := 16, u := [false, true, false, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2020200020202000002020002020200020202000202020000020200020202, 0x400040004000400000004000400040004000400040004000000040004000400)] },
  { a := true, r0 := 16, u := [false, true, false, true, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8080800080808000008080008080800080808000808080000080800080808, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, false, true, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x40104000401040000010400040104000401040004010400000104000401040, 0x400044004000440040004000400044004000440040004400400040004000440)] },
  { a := true, r0 := 16, u := [false, true, false, true, true, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x20802000208020000080200020802000208020002080200000802000208020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 9, u := [false, true, true, false, false, false, false], K := 7, warmups := [0x44444444440444444444444444044444], levels := [(true, 0xa828a22aa820222aa828a22aa820222a, 0x44444444440444444444444444044444)] },
  { a := true, r0 := 8, u := [false, true, true, false, false, true, false], K := 7, warmups := [0x46464446460444464646444646044446], levels := [(true, 0x51415849914048495141584991404849, 0x44444444440444444444444444044444)] },
  { a := true, r0 := 16, u := [false, true, true, false, true, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x808080000080800080800000008080008080800000808000808000000080800, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 15, u := [false, true, true, false, true, true, false], K := 9, warmups := [0x44000440440004444400040004000444040004404000040444000400040004444400044044000444440004000400044404000440400004044400040004000444, 0x4000440040004440400040004000440040004400000040404000400040004400400044004000444040004000400044004000440000004040400040004000440], levels := [(true, 0x2020200000202000202000000020200020002000002000000020000000202000202020000020200020200000002020002000200000200000002000000020200, 0x4000400040000000000040004000400040004000000040000000400040004000400040004000000000004000400040004000400000004000000040004000400)] },
  { a := true, r0 := 16, u := [false, true, true, true, false, false, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x2020002020000020202000002000002020200020200000202020000020000020, 0x400044004000444040004000400044404000440040004440400040004000444)] },
  { a := true, r0 := 16, u := [false, true, true, true, false, true, false], K := 8, warmups := [0x400044004000444040004000400044404000440040004440400040004000444], levels := [(true, 0x8080008080000080808000008000008080800080800000808080000080000080, 0x400040004000400040004000400040004000400040004000400040004000400)] },
  { a := true, r0 := 15, u := [false, true, true, true, true, false, false], K := 8, warmups := [0x4400044044000444440004000400044444000440440004444400040004000444], levels := [(true, 0x80a022a280202280828020228020028080a022a280202280828020228020028, 0x4400044044000444440004000400044444000440440004444400040004000444)] },
  { a := true, r0 := 9, u := [false, true, true, true, true, true, false], K := 7, warmups := [0x44444444440444444444444444044444], levels := [(true, 0xc9c9488989484889c9c9488989484889, 0x44444444440444444444444444044444)] }
]

theorem black7ParamTable_ok : black7ParamTable.all FParamStratifiedCert.check = true := by
  decide +kernel

/-- **All 32 length-7 black-padded infinite families** are excluded in every column of every
configuration with a leftmost black cell. -/
theorem not_eventually_black7ParamTable_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (c : FParamStratifiedCert) (hc : c ∈ black7ParamTable) (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) :=
  not_eventually_fParamStratified_leftmost hlo hzero j c
    (List.all_eq_true.mp black7ParamTable_ok c hc) r hr

/-- **All 32 length-7 black-padded infinite families** are excluded in every column of every
nonzero finite configuration. -/
theorem not_eventually_black7ParamTable_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (c : FParamStratifiedCert) (hc : c ∈ black7ParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r c.a ++ c.u) :=
  not_eventually_fParamStratified_finite hfin hne j c
    (List.all_eq_true.mp black7ParamTable_ok c hc) r hr

/-- **All 32 length-7 black-padded infinite families** are excluded on the single-seed center. -/
theorem not_eventually_black7ParamTable (c : FParamStratifiedCert) (hc : c ∈ black7ParamTable)
    (r : Nat) (hr : c.r0 ≤ r) :
    ¬ EventuallyWord (List.replicate r c.a ++ c.u) :=
  not_eventually_fParamStratified c (List.all_eq_true.mp black7ParamTable_ok c hc) r hr

/-! ### Part 3: Uniform Universal Length-7 Black-Padded Closure (`r ≥ 16`) -/

private def black7Covers (b1 b2 b3 b4 b5 : Bool) : Bool :=
  black7ParamTable.any (fun c =>
    decide (c.a = true ∧ c.r0 ≤ 16 ∧ c.u = [false, b1, b2, b3, b4, b5, false]))

private theorem black7Covers_all :
    ∀ b1 b2 b3 b4 b5 : Bool, black7Covers b1 b2 b3 b4 b5 = true := by
  decide

/-- **Universal length-7 black-padded exclusion (`1^r u`, `r ≥ 16`, every left-finite configuration):**
for EVERY 7-bit block `u` starting and ending white, every column `j` of every configuration with
a leftmost black cell excludes `1^r u` for all `r ≥ 16` (improving `Rule30BlackRuns`'s `r ≥ 18`
single-seed bound uniformly across all 32 blocks and all left-finite configurations). -/
theorem no_black_run_ge16_len7_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (u : List Bool) (hlen : u.length = 7)
    (hfirst : u.getD 0 false = false) (hlast : u.getD 6 false = false)
    (r : Nat) (hr : 16 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r true ++ u) := by
  rcases u with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, rest⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  subst hlen
  have hb0 : b0 = false := by simpa using hfirst
  have hb6 : b6 = false := by simpa using hlast
  subst hb0; subst hb6
  have hcov := black7Covers_all b1 b2 b3 b4 b5
  unfold black7Covers at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨c, hcMem, hcProp⟩ := hcov
  have ⟨ha, hr0, hu⟩ := of_decide_eq_true hcProp
  have h := not_eventually_black7ParamTable_leftmost hlo hzero j c hcMem r (by omega)
  rwa [ha, hu] at h

/-- **Universal length-7 black-padded exclusion (`1^r u`, `r ≥ 16`, every nonzero finite config).** -/
theorem no_black_run_ge16_len7_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int)
    (u : List Bool) (hlen : u.length = 7)
    (hfirst : u.getD 0 false = false) (hlast : u.getD 6 false = false)
    (r : Nat) (hr : 16 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r true ++ u) := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne
  exact no_black_run_ge16_len7_leftmost hlo hzero j u hlen hfirst hlast r hr

/-- **Universal length-7 black-padded exclusion (`1^r u`, `r ≥ 16`, single-seed center).** -/
theorem no_black_run_ge16_len7_seed (u : List Bool) (hlen : u.length = 7)
    (hfirst : u.getD 0 false = false) (hlast : u.getD 6 false = false)
    (r : Nat) (hr : 16 ≤ r) :
    ¬ EventuallyWord (List.replicate r true ++ u) := by
  intro hew
  have hlo : seed0 0 = true := rfl
  have hzero : ∀ p, p < 0 → seed0 p = false := fun p hp => by
    unfold seed0; simp [show p ≠ 0 by omega]
  exact no_black_run_ge16_len7_leftmost hlo hzero 0 u hlen hfirst hlast r hr
    ((eventuallyWordAt_seed0_iff _).2 hew)

/-! ### Part 4: Sub-9-Black-Shield Corollaries (`r ≥ 8`) and `0^r 1101001` (`r ≥ 10`) -/

/-- **`1^r 0000010`, `r ≥ 8`:** strictly below the 9-black shield
(`Rule30BlackRuns.eight_black_not_enough`) in every column of every nonzero finite configuration. -/
theorem not_eventually_ones_0000010_ge8_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 8 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r true ++ [false, false, false, false, false, true, false]) :=
  not_eventually_black7ParamTable_finite hfin hne j (black7ParamTable[1]) (by simp [black7ParamTable]) r hr

/-- **`1^r 0110010`, `r ≥ 8`:** strictly below the 9-black shield
in every column of every nonzero finite configuration. -/
theorem not_eventually_ones_0110010_ge8_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 8 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r true ++ [false, true, true, false, false, true, false]) :=
  not_eventually_black7ParamTable_finite hfin hne j (black7ParamTable[25]) (by simp [black7ParamTable]) r hr

/-- **Stratified tightening of `0^r 1101001` (`13 → 10`)** via a 3-hold-SCC `K = 10` certificate. -/
def cert_0r_1101001 : FParamStratifiedCert :=
  { a := false, r0 := 10, u := [true, true, false, true, false, false, true], K := 10, warmups := [0x28683028a120202820290022a120222b282820292020002220290062a02822230060302a802020292009002221200222282820212020102220280062a028222128683028a120202820290022a120222b282820292020002220290062a02822230060302a802020292009002221200222282820212020102220280062a0282221, 0x2028202020202028202800222020202a2028202020200020202800222020202200202022002020282008002220200022202820202020002020280022202020202028202020202028202800222020202a202820202020002020280022202020220020202200202028200800222020002220282020202000202028002220202020, 0x2020202020202020202000202020202020202020202000202020002020202020002020200020202020000020202000202020202020200020202000202020202020202020202020202020002020202020202020202020002020200020202020200020202000202020200000202020002020202020202000202020002020202020], levels := [(true, 0x400000000000000040000000400000004000000040000000400000004000000040000000000000004000000040000000400000004000000040000000400000004000000000000000400000004000000040000000400000004000000040000000400000000000000040000000400000004000000040000000400000004000, 0x20000000200000002000000020000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000200000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000), (false, 0x4000000104010000000004010000040040000001000100004000040100010000000004000101000040000001000104004100000100010000400004010001000040000001040100000000040100000400400000010001000040000401000100000000040001010000400000010001040041000001000100004000040100010, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020), (true, 0x1000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000010000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000, 0x2020200000202020202000200020202020202000002000200020002000202020002020000020200020000020002000202020200000200020002000200020202020202000002020202020002000202020202020000020002000200020002020200020200000202000200000200020002020202000002000200020002000202020), (false, 0x400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000004000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000, 0x2020200000202020202000200020202020202020002000002020002000202020002020000020202020000020002000202020202000200000002000200020202020202000002020202020002000202020202020200020000020200020002020200020200000202020200000200020002020202020002000000020002000202020), (true, 0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000, 0x2020202020202020202000202020202020202020202000202020002020202020002020200020202020000020202000202020202020200020202000202020202020202020202020202020002020202020202020202020002020200020202020200020202000202020200000202020002020202020202000202020002020202020)] }

theorem cert_0r_1101001_ok : cert_0r_1101001.check = true := by decide +kernel

/-- **`0^r 1101001` excluded for all `r ≥ 10`** in every column of every nonzero finite config. -/
theorem not_eventually_zeros_1101001_ge10_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 10 ≤ r) :
    ¬ EventuallyWordAt x j (List.replicate r false ++ [true, true, false, true, false, false, true]) :=
  not_eventually_fParamStratified_finite hfin hne j cert_0r_1101001 cert_0r_1101001_ok r hr

end Ruliology.CellularAutomata.Rule30BlackRunsLe8
