module

public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30ParametricStripCertificates

/-!
# Stratified and bit-parallel parametric strip certificates for Rule 30

Three certificate checkers for repeating words, each proved sound for every column of every
configuration with a leftmost black cell, hence for every nonzero finite configuration and the
single-seed center, whatever the transient:

- `FParamCert`, a witnessed bit-parallel parametric certificate for a family `a^r u`, `r ≥ r0`
  (`not_eventually_fParam_leftmost`, `not_eventually_fParam_finite`, `not_eventually_fParam`);
- `StratifiedCert`, a stratified bitmask-rank certificate for one word: the reachable strips are
  split into levels by a rank that cannot increase along a period, so it is eventually constant
  and only that level is checked (`not_eventually_stratified_leftmost`,
  `not_eventually_stratified_finite`, `not_eventually_stratified`), together with the `d`-fold
  period-repetition bridge (`repeatWord`, `eventuallyWordAt_repeat`,
  `not_eventually_repeat_leftmost`, `not_eventually_double_leftmost`) allowing a certificate on
  `w^d` to exclude eventual period `w`;
- `FParamStratifiedCert`, both together for a family (`not_eventually_fParamStratified_leftmost`,
  `not_eventually_fParamStratified_finite`, `not_eventually_fParamStratified`).

Set images are computed bit-parallel (`fimage`, proved sound in `fimage_mem`). Strip encodings
`EventuallyWordAt` / `EncAt` agree with `Rule30ParametricStripCertificates`
(`eventuallyWordAt_eq_parametric`, `encAt_eq_parametric`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30StratifiedStripCertificates

open Rule30Jen Rule30Prize Rule30Realization Rule30PeriodTwoSideways
open Rule30FiniteConfigs Rule30FiniteMaskedJen Rule30StripCertificates
-- Strip encodings are identified with `Rule30ParametricStripCertificates` below.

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

/-- The `d`-fold concatenation `w ++ ⋯ ++ w`. -/
def repeatWord (d : Nat) (w : List Bool) : List Bool :=
  (List.replicate d w).flatten

theorem repeatWord_length (d : Nat) (w : List Bool) :
    (repeatWord d w).length = d * w.length := by
  induction d with
  | zero => simp [repeatWord]
  | succ d ih =>
    simp only [repeatWord, List.replicate_succ, List.flatten_cons, List.length_append] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem repeatWord_two (w : List Bool) : repeatWord 2 w = w ++ w := by
  simp [repeatWord]

private theorem getD_repeatWord (w : List Bool) (hne : 0 < w.length) :
    ∀ (d i : Nat), i < d * w.length →
      (repeatWord d w).getD i false = w.getD (i % w.length) false
  | 0, i, hi => by simp at hi
  | d + 1, i, hi => by
    have hcons : repeatWord (d + 1) w = w ++ repeatWord d w := by
      simp [repeatWord, List.replicate_succ]
    rw [hcons]
    by_cases hlt : i < w.length
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt, Nat.mod_eq_of_lt hlt]
    · have hge : w.length ≤ i := by omega
      have hsub_lt : i - w.length < d * w.length := by
        rw [Nat.succ_mul] at hi; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
          ← List.getD_eq_getElem?_getD]
      rw [getD_repeatWord w hne d (i - w.length) hsub_lt]
      have hmod : (i - w.length) % w.length = i % w.length := by
        have h1 : w.length + (i - w.length) = i := by omega
        calc (i - w.length) % w.length
            = (w.length + (i - w.length)) % w.length := (Nat.add_mod_left _ _).symm
          _ = i % w.length := by rw [h1]
      rw [hmod]

private theorem getD_repeatWord_mod (d : Nat) (w : List Bool) (hd : 0 < d) (hne : 0 < w.length)
    (n : Nat) :
    (repeatWord d w).getD (n % (d * w.length)) false = w.getD (n % w.length) false := by
  have hpos : 0 < d * w.length := Nat.mul_pos hd hne
  have hlt : n % (d * w.length) < d * w.length := Nat.mod_lt n hpos
  rw [getD_repeatWord w hne d (n % (d * w.length)) hlt]
  have hdiv : w.length ∣ d * w.length := Nat.dvd_mul_left w.length d
  rw [Nat.mod_mod_of_dvd n hdiv]

/-- Any eventual `w`-tail is an eventual `repeatWord d w`-tail for every `d ≥ 1`. -/
theorem eventuallyWordAt_repeat {x : Int → Bool} {j : Int} {w : List Bool}
    {d : Nat} (hd : 0 < d) (hne : 0 < w.length) (h : EventuallyWordAt x j w) :
    EventuallyWordAt x j (repeatWord d w) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  rw [hT t ht, repeatWord_length, getD_repeatWord_mod d w hd hne (t - T)]

/-- Cyclic `d`-fold stratified certificate soundness for any configuration with a leftmost black
cell. -/
theorem not_eventually_repeat_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (d : Nat) (hd : 0 < d) (w : List Bool) (hne : 0 < w.length) (c : StratifiedCert)
    (hw : c.w = repeatWord d w) (hok : c.check = true) :
    ¬ EventuallyWordAt x j w := by
  intro hew
  have hrep := eventuallyWordAt_repeat hd hne hew
  rw [← hw] at hrep
  exact not_eventually_stratified_leftmost hlo hzero j c hok hrep

/-- Cyclic `d`-fold stratified certificate soundness for any nonzero finite configuration. -/
theorem not_eventually_repeat_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne_cfg : ∃ p, x p = true) (j : Int)
    (d : Nat) (hd : 0 < d) (w : List Bool) (hne : 0 < w.length) (c : StratifiedCert)
    (hw : c.w = repeatWord d w) (hok : c.check = true) :
    ¬ EventuallyWordAt x j w := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne_cfg
  exact not_eventually_repeat_leftmost hlo hzero j d hd w hne c hw hok

/-- Cyclic `d`-fold stratified certificate soundness for the single-seed center column. -/
theorem not_eventually_repeat (d : Nat) (hd : 0 < d) (w : List Bool) (hne : 0 < w.length)
    (c : StratifiedCert) (hw : c.w = repeatWord d w) (hok : c.check = true) :
    ¬ EventuallyWord w := by
  intro hew
  have hlo : seed0 0 = true := rfl
  have hzero : ∀ p, p < 0 → seed0 p = false := fun p hp => by
    unfold seed0; simp [show p ≠ 0 by omega]
  exact not_eventually_repeat_leftmost hlo hzero 0 d hd w hne c hw hok
    ((eventuallyWordAt_seed0_iff _).2 hew)

/-- Cyclic (`d = 2`) period-doubling bridge: any eventual `w`-tail is an eventual `w ++ w`-tail. -/
theorem eventuallyWordAt_double {x : Int → Bool} {j : Int} {w : List Bool}
    (hne : 0 < w.length) (h : EventuallyWordAt x j w) :
    EventuallyWordAt x j (w ++ w) := by
  rw [← repeatWord_two]
  exact eventuallyWordAt_repeat (by decide) hne h

theorem not_eventually_double_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (w : List Bool) (hne : 0 < w.length) (c : StratifiedCert)
    (hw : c.w = w ++ w) (hok : c.check = true) :
    ¬ EventuallyWordAt x j w :=
  not_eventually_repeat_leftmost hlo hzero j 2 (by decide) w hne c (by rw [repeatWord_two, hw]) hok

theorem not_eventually_double_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne_cfg : ∃ p, x p = true) (j : Int)
    (w : List Bool) (hne : 0 < w.length) (c : StratifiedCert)
    (hw : c.w = w ++ w) (hok : c.check = true) :
    ¬ EventuallyWordAt x j w :=
  not_eventually_repeat_finite hfin hne_cfg j 2 (by decide) w hne c (by rw [repeatWord_two, hw]) hok

theorem not_eventually_double (w : List Bool) (hne : 0 < w.length)
    (c : StratifiedCert) (hw : c.w = w ++ w) (hok : c.check = true) :
    ¬ EventuallyWord w :=
  not_eventually_repeat 2 (by decide) w hne c (by rw [repeatWord_two, hw]) hok

/-! ### Part 3: Parametric Stratified Rank Certificates (`FParamStratifiedCert`) -/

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

end Ruliology.CellularAutomata.Rule30StratifiedStripCertificates
