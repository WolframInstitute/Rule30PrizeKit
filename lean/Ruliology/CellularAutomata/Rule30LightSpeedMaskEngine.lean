module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30CoincidentForks
public import Ruliology.CellularAutomata.Rule30DiagonalWords
public import Ruliology.CellularAutomata.Rule30LightSpeedEntropy
public import Ruliology.CellularAutomata.Rule30Certificates.LightSpeedMaskCertificates

/-!
# Variable-width butterfly bitmask automaton engine, width-10 diagonal covers, and half-line reconstruction for Rule 30

Parameterized soundness and Collatz-Wielandt cover machinery for single and adjacent-pair
right-moving diagonals on arbitrary bi-infinite Rule 30 spacetimes
(`Rule30CoincidentForks.IsR30`), concrete width-10 certified cover bounds instantiated via
`decide +kernel` from `Rule30Certificates.LightSpeedMaskCertificates`, and certificate-free
forward and backward half-line reconstruction and cover-transfer theorems from adjacent pair
diagonals.

`Rule30LightSpeedEntropy` counts single right-diagonal words of length `n + 5`
(`Rule30DiagonalWords.Realizable`) via 30 length-5 windows (`50 * (9 / 5) ^ n` in
`Rule30LightSpeedEntropy.realizable_count`) and adjacent pair-diagonal readings of length `n + 6`
(`Rule30LightSpeedEntropy.pairReading`) via 208 length-6 windows (`439 * (199 / 100) ^ n` in
`Rule30LightSpeedEntropy.pairReading_count`). This module provides a general variable-width
automaton interface (`checkMaskAutomaton`, `checkPerronWeights`) parameterized by width `W ≥ 3`,
state count `n`, and abstract transition, mask, and integer weight functions without fixing a
concrete window length or representation format. At the right boundary of each width-`W` window,
`checkMaskAutomaton` checks a conservative sufficient successor set; after preprocessing, each
live transition applies `W - 2` butterfly stages to a `2 ^ W`-bit mask, and integer Perron weights
yield covering lists valid for every length `len : Nat` with no fixed-window offset.

1. `single_diag_cover_of_mask_automaton`: for any `W ≥ 3`, automaton parameters
   `(n, q0, p, q, minV, C)`, and functions `trans`, `masks`, `v` passing `checkMaskAutomaton`
   (alphabet size `2`) and `checkPerronWeights`, every length `len : Nat` admits a list `l` with
   `q ^ len * l.length ≤ C * p ^ len` covering `singleDiagWord X x0 len` for all `IsR30 X` and
   `x0 : Int`, and every `Rule30DiagonalWords.Realizable` word of length `len`.
2. `pair_diag_cover_of_mask_automaton`: under the same hypotheses with alphabet size `4`, every
   length `len : Nat` admits a list `l` with `q ^ len * l.length ≤ C * p ^ len` covering
   `pairDiagWord X x0 len` for all `IsR30 X` and `x0 : Int`, and every
   `Rule30LightSpeedEntropy.pairReading x p0 s len`.
3. `single_diag_cover_176`: instantiating `single_diag_cover_of_mask_automaton` on the 289-state
   width-10 certificate in `Rule30Certificates.LightSpeedMaskCertificates` (checked by
   `decide +kernel`) proves that for every `len : Nat` there is a covering list `l` with
   `100 ^ len * l.length ≤ 7 * 176 ^ len`, lowering the exponential base from `9 / 5 = 1.80` in
   `Rule30LightSpeedEntropy.realizable_count` to `176 / 100 = 1.76` (pointwise tighter on length
   `n + 5` from `n = 39`, length `44`, and valid for all `len : Nat` without offset).
4. `pair_diag_cover_1908`: instantiating `pair_diag_cover_of_mask_automaton` on the 299-state
   width-10 certificate in `Rule30Certificates.LightSpeedMaskCertificates` (checked by
   `decide +kernel`) proves that for every `len : Nat` there is a covering list `l` with
   `1000 ^ len * l.length ≤ 14 * 1908 ^ len`, lowering the exponential base from `199 / 100 = 1.99`
   in `Rule30LightSpeedEntropy.pairReading_count` to `1908 / 1000 = 1.908` (pointwise tighter on
   length `n + 6` from `n = 11`, length `17`, and valid for all `len : Nat` without offset).
5. `pair_diag_forward_and_backward_reconstruction_and_covers`: for every depth `d : Nat`,
   - forward under `WhiteLeftHalf X` (`∀ x < 0, X 0 x = false`), `pairDiagWord X 0 d` uniquely
     determines `X d x` for all `x < d`, and any finite cover `lp` of these pair words lifts to a
     cover `l` of `rowSlice X d (-d) (2 * d)` with `l.length ≤ lp.length` (the slice need not
     recover the pair word);
   - backward without any white-left assumption, agreement on `x < d` at time `d` together with
     `pairDiagWord X 0 d` uniquely determines `X 0 x` for all `x < 0`, and for every target `y0`
     and width `M : Nat`, any finite cover `lp` of the realized pair words lifts to a cover `l`
     of `rowSlice X 0 (-M) M` with `l.length ≤ lp.length`.

This module complements `Rule30DrivenRightCode` and `Rule30EastChannelCapacity` on right-diagonal
boundaries and `Rule30EntropicBorders` (`uniform_four_pow_lightcone_preimages` for the fixed-suffix
right-white contrast). Nothing here settles Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LightSpeedMaskEngine

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30CoincidentForks (IsR30)
open Rule30DiagonalWords (diag Realizable)
open Rule30LightSpeedEntropy (pairReading bv)

/-! ### Public predicates, diagonal observables, and parameterized checkers -/

/-- All cells strictly west of `0` are white at time `0`. -/
def WhiteLeftHalf (X : Nat → Int → Bool) : Prop :=
  ∀ x : Int, x < 0 → X 0 x = false

/-- Length-`n` word read along the right-moving diagonal `(t, x0 + t)` for `0 ≤ t < n`. -/
def singleDiagWord (X : Nat → Int → Bool) (x0 : Int) : Nat → List Bool
  | 0 => []
  | n + 1 => singleDiagWord X x0 n ++ [X n (x0 + (n : Int))]

/-- Length-`n` pair word read along adjacent right-moving diagonals `(t, x0 + t)` and
`(t, x0 + t + 1)` for `0 ≤ t < n`. -/
def pairDiagWord (X : Nat → Int → Bool) (x0 : Int) : Nat → List (Bool × Bool)
  | 0 => []
  | n + 1 => pairDiagWord X x0 n ++ [(X n (x0 + (n : Int)), X n (x0 + (n : Int) + 1))]

/-- Contiguous length-`k` horizontal slice `X t x0, ..., X t (x0 + k - 1)`. -/
def rowSlice (X : Nat → Int → Bool) (t : Nat) (x0 : Int) : Nat → List Bool
  | 0 => []
  | k + 1 => X t x0 :: rowSlice X t (x0 + 1) k

/-! ### Private bit-packing and butterfly automaton soundness proofs -/

private def packBitsP : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => packBitsP k f + bv (f k) * 2 ^ k

private theorem packBitsP_lt (W : Nat) (f : Nat → Bool) : packBitsP W f < 2 ^ W := by
  induction W with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [packBitsP, Nat.pow_succ]
    cases f k <;> simp [bv] <;> omega

private theorem add_mul_two_pow_testBit (a b n i : Nat) (ha : a < 2 ^ n) :
    (a + b * 2 ^ n).testBit i = if i < n then a.testBit i else b.testBit (i - n) := by
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide : 0 < 2)
    have hdiv : (a + b * 2 ^ n) / 2 ^ i = a / 2 ^ i + b * 2 ^ (n - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ hpos]
    have hev : (b * 2 ^ (n - i)) % 2 = 0 := by
      have h2 : 2 ^ (n - i) = 2 * 2 ^ (n - i - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      rw [h2, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
      exact Nat.mul_mod_right 2 _
    rw [hdiv]
    have hmod : (a / 2 ^ i + b * 2 ^ (n - i)) % 2 = (a / 2 ^ i) % 2 := by omega
    have h1 : ∀ m : Nat, (1 &&& m != 0) = decide (m % 2 = 1) := by
      intro m; rw [Nat.and_comm, Nat.and_one_is_mod]; cases h : m % 2 with
      | zero => rfl
      | succ r =>
        have hr : r = 0 := by omega
        subst hr; rfl
    rw [h1, h1, hmod]
  · simp only [hi, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 2 ^ n * 2 ^ (i - n) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm b (2 ^ n),
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem packBitsP_testBit (W : Nat) (f : Nat → Bool) (j : Nat) :
    (packBitsP W f).testBit j = if j < W then f j else false := by
  induction W with
  | zero => simp [packBitsP]
  | succ k ih =>
    simp only [packBitsP]
    rw [add_mul_two_pow_testBit (packBitsP k f) (bv (f k)) k j (packBitsP_lt k f), ih]
    by_cases hjk : j < k
    · simp [hjk, show j < k + 1 by omega]
    · by_cases hje : j = k
      · rw [hje]; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, show k < k + 1 by omega]
        cases f k <;> rfl
      · simp only [hjk, ↓reduceIte, show ¬ (j < k + 1) by omega]
        have hge : 1 ≤ j - k := by omega
        have hlt2 : bv (f k) < 2 ^ (j - k) := by
          have h2 : 2 ≤ 2 ^ (j - k) :=
            Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hge)
          cases f k <;> simp [bv] <;> omega
        exact Nat.testBit_lt_two_pow hlt2

private theorem testBit_pow2_pred (m j : Nat) :
    (2 ^ m - 1).testBit j = decide (j < m) := by
  by_cases hj : j < m
  · simp only [hj, decide_true]
    have h1 : 2 ^ m - 1 = (2 ^ j - 1) + (2 ^ (m - j) - 1) * 2 ^ j := by
      have hpow : 2 ^ m = 2 ^ (m - j) * 2 ^ j := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
      have hp1 : 1 ≤ 2 ^ j := Nat.pow_pos (by decide : 0 < 2)
      have hsm : (2 ^ (m - j) - 1) * 2 ^ j = 2 ^ (m - j) * 2 ^ j - 2 ^ j := by
        rw [Nat.sub_mul, Nat.one_mul]
      have hle : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hj)
      rw [hsm, ← hpow]; omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h1,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt (show 2 ^ j - 1 < 2 ^ j by
          have := Nat.pow_pos (by decide : 0 < 2) (n := j); omega),
        Nat.zero_add]
    have hodd : (2 ^ (m - j) - 1) % 2 = 1 := by
      have h2 : 2 ^ (m - j) = 2 * 2 ^ (m - j - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      have hp : 1 ≤ 2 ^ (m - j - 1) := Nat.pow_pos (by decide : 0 < 2)
      omega
    rw [Nat.and_comm, Nat.and_one_is_mod, hodd]; rfl
  · simp only [hj, decide_false]
    have hlt : 2 ^ m - 1 < 2 ^ j := by
      have hp : 1 ≤ 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
      have hle : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Nat.testBit_lt_two_pow hlt

private theorem one_shiftLeft_eq_pow (k : Nat) : 1 <<< k = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem testBit_one_shiftLeft (k u : Nat) :
    (1 <<< k).testBit u = decide (u = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : u = k
  · subst h; simp
  · by_cases hge : k ≤ u
    · have hgt : 1 ≤ u - k := by omega
      have hlt : 1 < 2 ^ (u - k) := by
        have h2 : 2 ≤ 2 ^ (u - k) :=
          Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hgt)
        omega
      simp [h, hge, Nat.testBit_lt_two_pow hlt]
    · simp [h, hge]

private def diagStateP (X : Nat → Int → Bool) (x0 : Int) (W t : Nat) : Nat :=
  packBitsP W (fun j => X t (x0 + (t : Int) + (j : Int)))

private def diagSymP (X : Nat → Int → Bool) (x0 : Int) (mb t : Nat) : Nat :=
  packBitsP mb (fun j => X t (x0 + (t : Int) + (j : Int)))

private def diagWordP (X : Nat → Int → Bool) (x0 : Int) (mb : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => diagWordP X x0 mb n ++ [diagSymP X x0 mb n]

private theorem diagWordP_length (X : Nat → Int → Bool) (x0 : Int) (mb n : Nat) :
    (diagWordP X x0 mb n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [diagWordP, ih]

private theorem diagWordP_mem_lt (X : Nat → Int → Bool) (x0 : Int) (mb n : Nat) :
    ∀ a ∈ diagWordP X x0 mb n, a < 2 ^ mb := by
  induction n with
  | zero => simp [diagWordP]
  | succ k ih =>
    intro a ha
    simp only [diagWordP, List.mem_append, List.mem_singleton] at ha
    rcases ha with h1 | rfl
    · exact ih a h1
    · exact packBitsP_lt mb _

private theorem diagSymP_eq_mod (X : Nat → Int → Bool) (x0 : Int) (W mb t : Nat) (hmb : mb ≤ W) :
    diagSymP X x0 mb t = diagStateP X x0 W t % 2 ^ mb := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [diagSymP, diagStateP, packBitsP_testBit, Nat.testBit_mod_two_pow, packBitsP_testBit]
  by_cases hj : j < mb
  · simp [hj, show j < W by omega]
  · simp [hj]

private theorem allBelowM_true_iff (m : Nat) (P : Nat → Bool) :
    allBelowM m P = true ↔ ∀ i < m, P i = true := by
  induction m with
  | zero => simp [allBelowM]
  | succ k ih =>
    simp only [allBelowM, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases hik : i < k
      · exact h1 i hik
      · have hie : i = k := by omega
        subst hie; exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

private theorem buildBitMask_testBit (p : Nat → Bool) (m u : Nat) :
    (buildBitMask p m).testBit u = (decide (u < m) && p u) := by
  induction m with
  | zero => simp [buildBitMask]
  | succ k ih =>
    simp only [buildBitMask, Nat.testBit_or, ih]
    by_cases huk : u < k
    · have hne : u ≠ k := by omega
      have h1 : (if p k then 1 <<< k else 0).testBit u = false := by
        cases p k
        · simp
        · simp only [↓reduceIte, testBit_one_shiftLeft, decide_eq_false hne]
      simp [h1, huk, show u < k + 1 by omega]
    · by_cases hue : u = k
      · subst hue
        cases hpk : p u
        · simp
        · simp only [↓reduceIte, testBit_one_shiftLeft, decide_true, Bool.true_or, Bool.and_true]
          exact (decide_eq_true (Nat.lt_succ_self u)).symm
      · have h1 : (if p k then 1 <<< k else 0).testBit u = false := by
          cases p k
          · simp
          · simp only [↓reduceIte, testBit_one_shiftLeft, decide_eq_false hue]
        simp [h1, huk, show ¬ (u < k + 1) by omega]

private theorem xor_pow_add_sub {u r : Nat} :
    (u.testBit r = false → u ^^^ (1 <<< r) = u + 2 ^ r) ∧
    (u.testBit r = true → u ≥ 2 ^ r ∧ u ^^^ (1 <<< r) = u - 2 ^ r) := by
  have h1 : ∀ a b : Nat, (∀ j, a.testBit j = b.testBit j) → a = b := fun a b h =>
    Nat.eq_of_testBit_eq h
  have hge_of_tb : ∀ m k, m.testBit k = true → 2 ^ k ≤ m := by
    intro m k htb
    exact Nat.le_of_not_lt fun hlt => by
      rw [Nat.testBit_lt_two_pow hlt] at htb
      exact Bool.false_ne_true htb
  have hadd_eq : ∀ x k, x.testBit k = false → x + 2 ^ k = x ^^^ (1 <<< k) := by
    intro x k hx
    have hlo : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 2))
    have hhi_even : (x / 2 ^ k) % 2 = 0 := by
      have := hx
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at this
      cases hmod : (x / 2 ^ k) % 2 with
      | zero => rfl
      | succ q =>
        have hq : q = 0 := by omega
        subst hq; simp [hmod] at this
    have hx_split : x = x % 2 ^ k + (x / 2 ^ k) * 2 ^ k := by
      rw [Nat.mul_comm]; exact (Nat.mod_add_div x (2 ^ k)).symm
    have hsum_split : x + 2 ^ k = x % 2 ^ k + (x / 2 ^ k + 1) * 2 ^ k := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, ← hx_split]
    apply h1; intro j
    rw [Nat.testBit_xor, testBit_one_shiftLeft, hsum_split,
        add_mul_two_pow_testBit _ _ k j hlo]
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte, show j ≠ k by omega, decide_false, Bool.xor_false]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hjk, Bool.true_and]
    · by_cases hje : j = k
      · subst hje
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, decide_true, hx, Bool.false_xor]
        rw [Nat.testBit_zero]
        have : (x / 2 ^ j + 1) % 2 = 1 := by omega
        simp [this]
      · simp only [hjk, ↓reduceIte, hje, decide_false, Bool.xor_false]
        have hpos : 1 ≤ j - k := by omega
        have hdiv_eq : (x / 2 ^ k + 1) / 2 ^ (j - k) = (x / 2 ^ k) / 2 ^ (j - k) := by
          have h2 : 2 ^ (j - k) = 2 * 2 ^ (j - k - 1) := by
            rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
          have hq : x / 2 ^ k = 2 * ((x / 2 ^ k) / 2) := by omega
          rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1; omega
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
        rw [hx_split, add_mul_two_pow_testBit _ _ k j hlo]
        simp only [hjk, ↓reduceIte]
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlo, Nat.zero_add]
  constructor
  · intro hf; exact (hadd_eq u r hf).symm
  · intro ht
    have hge := hge_of_tb u r ht
    refine ⟨hge, ?_⟩
    have hsub_f : (u - 2 ^ r).testBit r = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      have hp : 0 < 2 ^ r := Nat.pow_pos (by decide : 0 < 2)
      have hdiv : (u - 2 ^ r) / 2 ^ r = u / 2 ^ r - 1 := by
        have hmul : u = (u - 2 ^ r) + 1 * 2 ^ r := by omega
        have hEq := congrArg (· / 2 ^ r) hmul
        rw [Nat.add_mul_div_right _ _ hp] at hEq
        rw [hEq, Nat.add_sub_cancel]
      have hu_odd : (u / 2 ^ r) % 2 = 1 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at ht
        cases hmod : (u / 2 ^ r) % 2 with
        | zero => simp [hmod] at ht
        | succ q => omega
      rw [hdiv]
      have : (u / 2 ^ r - 1) % 2 = 0 := by omega
      simp [this]
    have hback := hadd_eq (u - 2 ^ r) r hsub_f
    rw [Nat.sub_add_cancel hge] at hback
    apply h1; intro j
    have := congrArg (fun z => z.testBit j) hback
    simp only [Nat.testBit_xor] at this ⊢
    rw [this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private def tStep (r u : Nat) : Nat :=
  if u.testBit (r + 1) || u.testBit (r + 2) then u ^^^ (1 <<< r) else u

private theorem tStep_lt {W r u : Nat} (hr : r < W) (hu : u < 2 ^ W) :
    tStep r u < 2 ^ W := by
  unfold tStep
  split
  · apply lt_of_hi_zero
    intro j hj
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) hj)),
        testBit_one_shiftLeft, decide_eq_false (by omega)]
    rfl
  · exact hu
where
  lt_of_hi_zero {a k : Nat} (h : ∀ j, k ≤ j → a.testBit j = false) : a < 2 ^ k := by
    have heq : a = a % 2 ^ k := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj : j < k
      · simp [hj]
      · simp [hj, h j (by omega)]
    rw [heq]; exact Nat.mod_lt a (Nat.pow_pos (by decide : 0 < 2))

private def applyTSteps : Nat → Nat → Nat
  | 0, u => u
  | r + 1, u => tStep r (applyTSteps r u)

private theorem applyTSteps_spec {W r s : Nat} (hr : r ≤ W - 2) (hs : s < 2 ^ W) :
    applyTSteps r s < 2 ^ W ∧
    (∀ i < r, (applyTSteps r s).testBit i = (s.testBit i ^^ (s.testBit (i + 1) || s.testBit (i + 2)))) ∧
    (∀ i, r ≤ i → (applyTSteps r s).testBit i = s.testBit i) := by
  induction r with
  | zero => exact ⟨hs, fun i hi => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨hlt, hlo, hhi⟩ := ih (by omega)
    have hlt' : tStep k (applyTSteps k s) < 2 ^ W := tStep_lt (by omega) hlt
    refine ⟨hlt', ?_, ?_⟩
    · intro i hi
      simp only [applyTSteps, tStep]
      rw [hhi (k + 1) (by omega), hhi (k + 2) (by omega)]
      by_cases hik : i < k
      · split
        · rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_false (by omega), Bool.xor_false]
          exact hlo i hik
        · exact hlo i hik
      · have hie : i = k := by omega
        subst hie
        split <;> rename_i hc
        · rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_true rfl, hhi i (Nat.le_refl i), hc]
        · have hcf : (s.testBit (i + 1) || s.testBit (i + 2)) = false := by
            cases h : (s.testBit (i + 1) || s.testBit (i + 2)) <;> simp_all
          rw [hhi i (Nat.le_refl i), hcf, Bool.xor_false]
    · intro i hi
      simp only [applyTSteps, tStep]
      split
      · rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_false (by omega), Bool.xor_false]
        exact hhi i (by omega)
      · exact hhi i (by omega)

private theorem applyButterfly_testBit {W r F u : Nat} (hW : 3 ≤ W) (hr : r ≤ W - 2)
    (hu : u < 2 ^ W) :
    (applyButterfly F (butterflyStages W r)).testBit u = F.testBit (applyTSteps r u) := by
  induction r generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [butterflyStages, applyButterfly]
    rw [ih (by omega)]
    let v := applyTSteps k u
    have hv_lt : v < 2 ^ W := (applyTSteps_spec (by omega) hu).1
    have hns : 1 <<< W = 2 ^ W := one_shiftLeft_eq_pow W
    have hS : 1 <<< k = 2 ^ k := one_shiftLeft_eq_pow k
    let A := buildBitMask (fun w => !(w.testBit k) && (w.testBit (k + 1) || w.testBit (k + 2))) (1 <<< W)
    let B := A <<< (1 <<< k)
    let K := ((1 <<< (1 <<< W)) - 1) ^^^ (A ||| B)
    have hA_tb : ∀ z, A.testBit z =
        (decide (z < 2 ^ W) && (!(z.testBit k) && (z.testBit (k + 1) || z.testBit (k + 2)))) := by
      intro z; simp only [A, buildBitMask_testBit, hns]
    have hsub_tb_true : ∀ z, 2 ^ k ≤ z → z.testBit k = false → (z - 2 ^ k).testBit k = true := by
      intro z hge hzk
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      have hp : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
      have hdiv : (z - 2 ^ k) / 2 ^ k = z / 2 ^ k - 1 := by
        have hmul : z = (z - 2 ^ k) + 1 * 2 ^ k := by omega
        have hEq := congrArg (· / 2 ^ k) hmul
        rw [Nat.add_mul_div_right _ _ hp] at hEq
        rw [hEq, Nat.add_sub_cancel]
      have hz_ev : (z / 2 ^ k) % 2 = 0 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at hzk
        cases hmod : (z / 2 ^ k) % 2 with
        | zero => rfl
        | succ q =>
          have hq : q = 0 := by omega
          subst hq; simp [hmod] at hzk
      have hpos_div : 1 ≤ z / 2 ^ k := by
        have := Nat.div_le_div_right (c := 2 ^ k) hge
        rwa [Nat.div_self hp] at this
      rw [hdiv]
      have : (z / 2 ^ k - 1) % 2 = 1 := by omega
      simp [this]
    change (((F &&& K) ||| ((F &&& A) <<< (1 <<< k)) ||| ((F &&& B) >>> (1 <<< k))).testBit v) =
      F.testBit (applyTSteps (k + 1) u)
    have hB_tb : ∀ z, z < 2 ^ W → B.testBit z = (z.testBit k && (z.testBit (k + 1) || z.testBit (k + 2))) := by
      intro z hz
      change (A <<< (1 <<< k)).testBit z = _
      rw [Nat.testBit_shiftLeft, hS]
      cases hzk : z.testBit k
      · simp only [Bool.false_and]
        by_cases hge : 2 ^ k ≤ z
        · simp only [decide_eq_true hge, hA_tb, hsub_tb_true z hge hzk,
                     Bool.not_true, Bool.false_and, Bool.and_false]
        · simp [hge]
      · obtain ⟨hge, hsub⟩ := xor_pow_add_sub.2 hzk
        have hlt_sub : (z ^^^ (1 <<< k)) < 2 ^ W := by
          have hle : z - 2 ^ k ≤ z := Nat.sub_le z (2 ^ k)
          rw [hsub]; omega
        have htb_k : (z ^^^ (1 <<< k)).testBit k = false := by
          rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_true rfl, hzk]; rfl
        have htb1 : (z ^^^ (1 <<< k)).testBit (k + 1) = z.testBit (k + 1) := by
          rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_false (by omega), Bool.xor_false]
        have htb2 : (z ^^^ (1 <<< k)).testBit (k + 2) = z.testBit (k + 2) := by
          rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_false (by omega), Bool.xor_false]
        rw [decide_eq_true hge, Bool.true_and, ← hsub, hA_tb, decide_eq_true hlt_sub, htb_k, htb1, htb2]
        simp
    have hK_tb : K.testBit v = !(v.testBit (k + 1) || v.testBit (k + 2)) := by
      change (((1 <<< (1 <<< W)) - 1) ^^^ (A ||| B)).testBit v = _
      rw [Nat.testBit_xor, Nat.testBit_or, hns, one_shiftLeft_eq_pow,
          testBit_pow2_pred, decide_eq_true hv_lt, hA_tb v, hB_tb v hv_lt, decide_eq_true hv_lt]
      cases v.testBit k <;> cases (v.testBit (k + 1) || v.testBit (k + 2)) <;> rfl
    have hL_tb : ((F &&& A) <<< (1 <<< k)).testBit v =
        (B.testBit v && F.testBit (v ^^^ (1 <<< k))) := by
      rw [Nat.testBit_shiftLeft, hS]
      cases hvk : v.testBit k
      · rw [hB_tb v hv_lt, hvk, Bool.false_and, Bool.false_and]
        by_cases hge : 2 ^ k ≤ v
        · rw [decide_eq_true hge, Bool.true_and, Nat.testBit_and, hA_tb,
              hsub_tb_true v hge hvk]
          simp
        · simp [hge]
      · obtain ⟨hge, hsub⟩ := xor_pow_add_sub.2 hvk
        have hlt_sub : (v ^^^ (1 <<< k)) < 2 ^ W := by
          have hle : v - 2 ^ k ≤ v := Nat.sub_le v (2 ^ k)
          rw [hsub]; omega
        have htb_k : (v ^^^ (1 <<< k)).testBit k = false := by
          rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_true rfl, hvk]; rfl
        have htb1 : (v ^^^ (1 <<< k)).testBit (k + 1) = v.testBit (k + 1) := by
          rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_false (by omega), Bool.xor_false]
        have htb2 : (v ^^^ (1 <<< k)).testBit (k + 2) = v.testBit (k + 2) := by
          rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_false (by omega), Bool.xor_false]
        rw [decide_eq_true hge, Bool.true_and, Nat.testBit_and, ← hsub, hA_tb, hB_tb v hv_lt,
            decide_eq_true hlt_sub, htb_k, htb1, htb2, hvk, ← hS]
        simp [Bool.and_comm]
    have hR_tb : ((F &&& B) >>> (1 <<< k)).testBit v =
        (A.testBit v && F.testBit (v ^^^ (1 <<< k))) := by
      rw [Nat.testBit_shiftRight, Nat.testBit_and, hS]
      cases hvk : v.testBit k
      · have hadd := xor_pow_add_sub.1 hvk
        have hlt_add : v + 2 ^ k < 2 ^ W := by
          rw [← hadd]
          have hlt2 : ∀ a : Nat, (∀ j, W ≤ j → a.testBit j = false) → a < 2 ^ W := by
            intro a ha
            have heq : a = a % 2 ^ W := by
              apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_mod_two_pow]
              by_cases hj : j < W
              · simp [hj]
              · simp [hj, ha j (by omega)]
            rw [heq]; exact Nat.mod_lt a (Nat.pow_pos (by decide : 0 < 2))
          apply hlt2; intro j hj
          rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv_lt (Nat.pow_le_pow_right (by omega) hj)),
              testBit_one_shiftLeft, decide_eq_false (by omega)]; rfl
        have hcomm : 2 ^ k + v = v ^^^ (1 <<< k) := by rw [Nat.add_comm, hadd]
        have htb_k : (v ^^^ (1 <<< k)).testBit k = true := by
          rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_true rfl, hvk]; rfl
        have htb1 : (v ^^^ (1 <<< k)).testBit (k + 1) = v.testBit (k + 1) := by
          rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_false (by omega), Bool.xor_false]
        have htb2 : (v ^^^ (1 <<< k)).testBit (k + 2) = v.testBit (k + 2) := by
          rw [Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_false (by omega), Bool.xor_false]
        rw [hcomm, hB_tb _ (by rwa [← hcomm, Nat.add_comm]), hA_tb v, decide_eq_true hv_lt,
            hvk, htb_k, htb1, htb2, ← hS]
        simp [Bool.and_comm]
      · rw [hA_tb v, hvk]
        have hB0 : B.testBit (2 ^ k + v) = false := by
          change (A <<< (1 <<< k)).testBit (2 ^ k + v) = false
          rw [Nat.testBit_shiftLeft, hS, decide_eq_true (by omega : 2 ^ k ≤ 2 ^ k + v),
              Bool.true_and, Nat.add_sub_cancel_left, hA_tb v, hvk]
          simp
        rw [hB0]; simp
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, hK_tb, hL_tb, hR_tb,
        hA_tb v, hB_tb v hv_lt, decide_eq_true hv_lt]
    simp only [Bool.true_and, applyTSteps, tStep]
    cases v.testBit k <;> cases (v.testBit (k + 1) || v.testBit (k + 2)) <;> simp <;> rfl

private theorem f0_sound {W mnc : Nat} {X : Nat → Int → Bool} (hR : IsR30 X)
    (x0 : Int) (t : Nat) (hW : 3 ≤ W) :
    let qShift := 1 <<< (W - 2)
    let qMask := (1 <<< qShift) - 1
    let q00 := mnc &&& qMask
    let q10 := (mnc >>> qShift) &&& qMask
    let q01 := (mnc >>> (2 * qShift)) &&& qMask
    let q11 := (mnc >>> (3 * qShift)) &&& qMask
    let ok0 := q00 &&& q01
    let ok1 := q10 &&& q11
    let okB := ok0 &&& ok1
    let F0 := okB ||| (okB <<< qShift) ||| (ok1 <<< (2 * qShift)) ||| (ok0 <<< (3 * qShift))
    F0.testBit (applyTSteps (W - 2) (diagStateP X x0 W t)) = true →
    mnc.testBit (diagStateP X x0 W (t + 1)) = true := by
  intro qShift qMask q00 q10 q01 q11 ok0 ok1 okB F0 hF
  let s := diagStateP X x0 W t
  let s' := diagStateP X x0 W (t + 1)
  let u := applyTSteps (W - 2) s
  have hqs : qShift = 2 ^ (W - 2) := one_shiftLeft_eq_pow (W - 2)
  have hqm : qMask = 2 ^ qShift - 1 := by simp [qMask, one_shiftLeft_eq_pow]
  have hs_lt : s < 2 ^ W := packBitsP_lt W _
  have hs'_lt : s' < 2 ^ W := packBitsP_lt W _
  have hu_spec := applyTSteps_spec (W := W) (r := W - 2) (s := s) (Nat.le_refl _) hs_lt
  have hu_lt : u < 2 ^ W := hu_spec.1
  have hs_bit : ∀ j < W, s.testBit j = X t (x0 + (t : Int) + (j : Int)) := fun j hj => by
    simp only [s, diagStateP, packBitsP_testBit, hj, ↓reduceIte]
  have hs'_bit : ∀ j < W, s'.testBit j = X (t + 1) (x0 + ((t + 1 : Nat) : Int) + (j : Int)) := fun j hj => by
    simp only [s', diagStateP, packBitsP_testBit, hj, ↓reduceIte]
  have hdet_eq : ∀ j < W - 2, u.testBit j = s'.testBit j := fun j hj => by
    rw [hu_spec.2.1 j hj, hs_bit j (by omega), hs_bit (j + 1) (by omega), hs_bit (j + 2) (by omega),
        hs'_bit j (by omega), hR t (x0 + ((t + 1 : Nat) : Int) + (j : Int))]
    have e1 : x0 + ((t + 1 : Nat) : Int) + (j : Int) - 1 = x0 + (t : Int) + (j : Int) := by omega
    have e3 : x0 + ((t + 1 : Nat) : Int) + (j : Int) + 1 = x0 + (t : Int) + ((j + 2 : Nat) : Int) := by omega
    have e2 : x0 + ((t + 1 : Nat) : Int) + (j : Int) = x0 + (t : Int) + ((j + 1 : Nat) : Int) := by omega
    rw [e1, e3, e2]; rfl
  let det := u % qShift
  have hdet_lt : det < qShift := Nat.mod_lt u (by rw [hqs]; exact Nat.pow_pos (by decide : 0 < 2))
  have hdet_eq_s' : s' % qShift = det := by
    apply Nat.eq_of_testBit_eq; intro j
    simp only [det, hqs, Nat.testBit_mod_two_pow]
    by_cases hj : j < W - 2
    · simp [hj, (hdet_eq j hj).symm]
    · simp [hj]
  have hdecom : ∀ z < 2 ^ W,
      z = z % qShift + bv (z.testBit (W - 2)) * qShift + bv (z.testBit (W - 1)) * (2 * qShift) := by
    intro z hz
    have hlt_m : z % 2 ^ (W - 2) < 2 ^ (W - 2) := Nat.mod_lt z (Nat.pow_pos (by decide : 0 < 2))
    have hlt_mid : z % 2 ^ (W - 2) + bv (z.testBit (W - 2)) * 2 ^ (W - 2) < 2 ^ (W - 1) := by
      have hp : 2 ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      cases z.testBit (W - 2) <;> simp [bv] <;> omega
    apply Nat.eq_of_testBit_eq; intro j
    have h2qs : 2 * qShift = 2 ^ (W - 1) := by
      rw [hqs, Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    rw [h2qs, hqs, add_mul_two_pow_testBit _ _ (W - 1) j hlt_mid]
    by_cases hj1 : j < W - 1
    · simp only [hj1, ↓reduceIte]
      rw [add_mul_two_pow_testBit _ _ (W - 2) j hlt_m]
      by_cases hj2 : j < W - 2
      · simp [hj2, Nat.testBit_mod_two_pow]
      · have hje : j = W - 2 := by omega
        rw [hje]; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
        cases z.testBit (W - 2) <;> rfl
    · simp only [hj1, ↓reduceIte]
      by_cases hje : j = W - 1
      · rw [hje]; simp only [Nat.sub_self]; cases z.testBit (W - 1) <;> rfl
      · have hge : W ≤ j := by omega
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) hge))]
        have hge2 : 1 ≤ j - (W - 1) := by omega
        have hlt2 : bv (z.testBit (W - 1)) < 2 ^ (j - (W - 1)) := by
          have h2 : 2 ≤ 2 ^ (j - (W - 1)) :=
            Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hge2)
          cases z.testBit (W - 1) <;> simp [bv] <;> omega
        exact (Nat.testBit_lt_two_pow hlt2).symm
  have hu_eq : u = det + bv (s.testBit (W - 2)) * qShift + bv (s.testBit (W - 1)) * (2 * qShift) := by
    have := hdecom u hu_lt
    rw [hu_spec.2.2 (W - 2) (Nat.le_refl _), hu_spec.2.2 (W - 1) (by omega)] at this
    exact this
  have hs'_eq : s' = det + bv (s'.testBit (W - 2)) * qShift + bv (s'.testBit (W - 1)) * (2 * qShift) := by
    have := hdecom s' hs'_lt
    rwa [hdet_eq_s'] at this
  have hnw2_forced : s.testBit (W - 1) = true → s'.testBit (W - 2) = !(s.testBit (W - 2)) := by
    intro hbw1
    rw [hs'_bit (W - 2) (by omega), hR t (x0 + ((t + 1 : Nat) : Int) + ((W - 2 : Nat) : Int))]
    have e1 : x0 + ((t + 1 : Nat) : Int) + ((W - 2 : Nat) : Int) - 1 = x0 + (t : Int) + ((W - 2 : Nat) : Int) := by omega
    have e2 : x0 + ((t + 1 : Nat) : Int) + ((W - 2 : Nat) : Int) = x0 + (t : Int) + ((W - 1 : Nat) : Int) := by omega
    rw [e1, e2, ← hs_bit (W - 2) (by omega), ← hs_bit (W - 1) (by omega), hbw1]
    cases s.testBit (W - 2) <;> rfl
  have hq_tb : ∀ (c x : Nat), x < qShift → ((mnc >>> (c * qShift)) &&& qMask).testBit x = mnc.testBit (c * qShift + x) := by
    intro c x hx
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hqm, testBit_pow2_pred, decide_eq_true hx, Bool.and_true]
  have hq_hi : ∀ (c x : Nat), qShift ≤ x → ((mnc >>> (c * qShift)) &&& qMask).testBit x = false := by
    intro c x hx
    rw [Nat.testBit_and, hqm, testBit_pow2_pred, decide_eq_false (by omega), Bool.and_false]
  have hok0_hi : ∀ x, qShift ≤ x → ok0.testBit x = false := fun x hx => by
    have h0 := hq_hi 0 x hx
    simp only [Nat.zero_mul, Nat.shiftRight_zero] at h0
    change (q00 &&& q01).testBit x = false
    rw [Nat.testBit_and, show q00.testBit x = false from h0]; rfl
  have hok1_hi : ∀ x, qShift ≤ x → ok1.testBit x = false := fun x hx => by
    have h1 := hq_hi 1 x hx
    simp only [Nat.one_mul] at h1
    change (q10 &&& q11).testBit x = false
    rw [Nat.testBit_and, show q10.testBit x = false from h1]; rfl
  have hokB_hi : ∀ x, qShift ≤ x → okB.testBit x = false := fun x hx => by
    change (ok0 &&& ok1).testBit x = false
    rw [Nat.testBit_and, hok0_hi x hx]; rfl
  have hF0_0 : F0.testBit det = okB.testBit det := by
    simp only [F0, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h1 : ¬ (qShift ≤ det) := by omega
    have h2 : ¬ (2 * qShift ≤ det) := by omega
    have h3 : ¬ (3 * qShift ≤ det) := by omega
    simp [h1, h2, h3]
  have hF0_1 : F0.testBit (det + qShift) = okB.testBit det := by
    simp only [F0, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h0 : okB.testBit (det + qShift) = false := hokB_hi _ (by omega)
    have h1 : qShift ≤ det + qShift := by omega
    have h1s : det + qShift - qShift = det := by omega
    have h2 : ¬ (2 * qShift ≤ det + qShift) := by omega
    have h3 : ¬ (3 * qShift ≤ det + qShift) := by omega
    simp [h0, h1, h1s, h2, h3]
  have hF0_2 : F0.testBit (det + 2 * qShift) = ok1.testBit det := by
    simp only [F0, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h0 : okB.testBit (det + 2 * qShift) = false := hokB_hi _ (by omega)
    have h1 : qShift ≤ det + 2 * qShift := by omega
    have h1b : okB.testBit (det + 2 * qShift - qShift) = false := hokB_hi _ (by omega)
    have h2 : 2 * qShift ≤ det + 2 * qShift := by omega
    have h2s : det + 2 * qShift - 2 * qShift = det := by omega
    have h3 : ¬ (3 * qShift ≤ det + 2 * qShift) := by omega
    simp [h0, h1, h1b, h2, h2s, h3]
  have hF0_3 : F0.testBit (det + 3 * qShift) = ok0.testBit det := by
    simp only [F0, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h0 : okB.testBit (det + 3 * qShift) = false := hokB_hi _ (by omega)
    have h1 : qShift ≤ det + 3 * qShift := by omega
    have h1b : okB.testBit (det + 3 * qShift - qShift) = false := hokB_hi _ (by omega)
    have h2 : 2 * qShift ≤ det + 3 * qShift := by omega
    have h2b : ok1.testBit (det + 3 * qShift - 2 * qShift) = false := hok1_hi _ (by omega)
    have h3 : 3 * qShift ≤ det + 3 * qShift := by omega
    have h3s : det + 3 * qShift - 3 * qShift = det := by omega
    simp [h0, h1, h1b, h2, h2b, h3, h3s]
  have hok0_mnc : ok0.testBit det = (mnc.testBit det && mnc.testBit (2 * qShift + det)) := by
    change (q00 &&& q01).testBit det = _
    rw [Nat.testBit_and]
    have h0 := hq_tb 0 det hdet_lt
    simp only [Nat.zero_mul, Nat.shiftRight_zero, Nat.zero_add] at h0
    rw [show q00.testBit det = mnc.testBit det from h0, hq_tb 2 det hdet_lt]
  have hok1_mnc : ok1.testBit det = (mnc.testBit (qShift + det) && mnc.testBit (3 * qShift + det)) := by
    change (q10 &&& q11).testBit det = _
    rw [Nat.testBit_and]
    have h1 := hq_tb 1 det hdet_lt
    simp only [Nat.one_mul] at h1
    rw [show q10.testBit det = mnc.testBit (qShift + det) from h1, hq_tb 3 det hdet_lt]
  have hokB_mnc : okB.testBit det =
      ((mnc.testBit det && mnc.testBit (2 * qShift + det)) &&
       (mnc.testBit (qShift + det) && mnc.testBit (3 * qShift + det))) := by
    change (ok0 &&& ok1).testBit det = _
    rw [Nat.testBit_and, hok0_mnc, hok1_mnc]
  change mnc.testBit s' = true
  rw [hs'_eq]
  change F0.testBit u = true at hF
  rw [hu_eq] at hF
  cases hbw1 : s.testBit (W - 1)
  · cases hbw2 : s.testBit (W - 2)
    · rw [hbw1, hbw2] at hF
      have hF' : F0.testBit det = true := by simpa [bv] using hF
      rw [hF0_0, hokB_mnc] at hF'
      simp only [Bool.and_eq_true] at hF'
      cases s'.testBit (W - 2) <;> cases s'.testBit (W - 1)
      · simpa [bv] using hF'.1.1
      · simpa [bv, Nat.add_comm] using hF'.1.2
      · simpa [bv, Nat.add_comm] using hF'.2.1
      · have he : det + bv true * qShift + bv true * (2 * qShift) = 3 * qShift + det := by
          simp [bv]; omega
        rw [he]; exact hF'.2.2
    · rw [hbw1, hbw2] at hF
      have hF' : F0.testBit (det + qShift) = true := by simpa [bv] using hF
      rw [hF0_1, hokB_mnc] at hF'
      simp only [Bool.and_eq_true] at hF'
      cases s'.testBit (W - 2) <;> cases s'.testBit (W - 1)
      · simpa [bv] using hF'.1.1
      · simpa [bv, Nat.add_comm] using hF'.1.2
      · simpa [bv, Nat.add_comm] using hF'.2.1
      · have he : det + bv true * qShift + bv true * (2 * qShift) = 3 * qShift + det := by
          simp [bv]; omega
        rw [he]; exact hF'.2.2
  · have hfor := hnw2_forced hbw1
    rw [hfor]
    cases hbw2 : s.testBit (W - 2)
    · rw [hbw1, hbw2] at hF
      have hF' : F0.testBit (det + 2 * qShift) = true := by simpa [bv] using hF
      rw [hF0_2, hok1_mnc, Bool.and_eq_true] at hF'
      cases s'.testBit (W - 1)
      · have he : det + bv (!false) * qShift + bv false * (2 * qShift) = qShift + det := by
          simp [bv]; omega
        rw [he]; exact hF'.1
      · have he : det + bv (!false) * qShift + bv true * (2 * qShift) = 3 * qShift + det := by
          simp [bv]; omega
        rw [he]; exact hF'.2
    · rw [hbw1, hbw2] at hF
      have he3 : det + bv true * qShift + bv true * (2 * qShift) = det + 3 * qShift := by
        simp [bv]; omega
      have hF' : F0.testBit (det + 3 * qShift) = true := by rwa [he3] at hF
      rw [hF0_3, hok0_mnc, Bool.and_eq_true] at hF'
      cases s'.testBit (W - 1)
      · simpa [bv] using hF'.1
      · simpa [bv, Nat.add_comm] using hF'.2

private def dfaRunP (n : Nat) (trans : Nat → Nat → Nat) : Nat → List Nat → Option Nat
  | c, [] => if c < n then some c else none
  | c, sym :: rest =>
    if c < n then
      let nc := trans c sym
      if nc < n then dfaRunP n trans nc rest else none
    else none

private theorem dfaRunP_append (n : Nat) (trans : Nat → Nat → Nat) (c : Nat) (w1 w2 : List Nat) :
    dfaRunP n trans c (w1 ++ w2) =
      match dfaRunP n trans c w1 with
      | none => none
      | some c1 => dfaRunP n trans c1 w2 := by
  induction w1 generalizing c with
  | nil =>
    simp only [List.nil_append, dfaRunP]
    by_cases hc : c < n
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      cases w2 <;> simp [dfaRunP, hc]
  | cons sym rest ih =>
    simp only [List.cons_append, dfaRunP]
    split
    · split
      · exact ih _
      · rfl
    · rfl

private theorem bitmask_dfa_sound (W mb n q0 : Nat) (trans : Nat → Nat → Nat) (masks : Nat → Nat)
    (hW : 3 ≤ W) (hmb1 : 1 ≤ mb) (hmb2 : mb ≤ 2) (hmbW : mb ≤ W)
    (hchk : checkMaskAutomaton W mb n q0 trans masks = true)
    (X : Nat → Int → Bool) (hR : IsR30 X) (x0 : Int) (nLen : Nat) :
    ∃ c, c < n ∧
      dfaRunP n trans q0 (diagWordP X x0 mb nLen) = some c ∧
      (masks c).testBit (diagStateP X x0 W nLen) = true := by
  unfold checkMaskAutomaton at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨hq0, hmask0⟩, hall⟩ := hchk
  have hnsym : 1 <<< mb = 2 ^ mb := one_shiftLeft_eq_pow mb
  have hnst : 1 <<< W = 2 ^ W := one_shiftLeft_eq_pow W
  induction nLen with
  | zero =>
    refine ⟨q0, hq0, ?_, ?_⟩
    · simp [diagWordP, dfaRunP, hq0]
    · have hlt0 : diagStateP X x0 W 0 < 2 ^ W := packBitsP_lt W _
      rw [hmask0, one_shiftLeft_eq_pow, hnst, testBit_pow2_pred, decide_eq_true hlt0]
  | succ t ih =>
    obtain ⟨c, hc, hrun, hmc⟩ := ih
    have hall_c := (allBelowM_true_iff n _).mp hall c hc
    let sym := diagSymP X x0 mb t
    have hsym_lt : sym < 2 ^ mb := packBitsP_lt mb _
    have hall_cs := (allBelowM_true_iff (1 <<< mb) _).mp hall_c sym (by rwa [hnsym])
    let s := diagStateP X x0 W t
    have hs_lt : s < 2 ^ W := packBitsP_lt W _
    have hs_mod : s % 2 ^ mb = sym := (diagSymP_eq_mod X x0 W mb t hmbW).symm
    let smFn : Nat → Nat := fun s0 =>
      match s0 with
      | 0 => buildBitMask (fun u => u % (1 <<< mb) == 0) (1 <<< W)
      | 1 => buildBitMask (fun u => u % (1 <<< mb) == 1) (1 <<< W)
      | 2 => if 1 <<< mb > 2 then buildBitMask (fun u => u % (1 <<< mb) == 2) (1 <<< W) else 0
      | _ => if 1 <<< mb > 3 then buildBitMask (fun u => u % (1 <<< mb) == 3) (1 <<< W) else 0
    have hsm_eq : smFn sym = buildBitMask (fun u => u % (1 <<< mb) == sym) (1 <<< W) := by
      have hsym_lt4 : sym < 4 := by
        have h24 : 2 ^ mb ≤ 4 := by
          match mb, hmb1, hmb2 with
          | 1, _, _ => decide
          | 2, _, _ => decide
        omega
      have hgen : ∀ s0, s0 < 2 ^ mb → s0 < 4 →
          smFn s0 = buildBitMask (fun u => u % (1 <<< mb) == s0) (1 <<< W) := by
        intro s0 h1 h4
        match s0 with
        | 0 => rfl
        | 1 => rfl
        | 2 =>
          have hgt2 : 1 <<< mb > 2 := by rw [hnsym]; omega
          simp [smFn, hgt2]
        | 3 =>
          have hgt3 : 1 <<< mb > 3 := by rw [hnsym]; omega
          simp [smFn, hgt3]
        | _ + 4 => omega
      exact hgen sym hsym_lt hsym_lt4
    have hsm_tb : (smFn sym).testBit s = true := by
      rw [hsm_eq, buildBitMask_testBit, hnst, hnsym, decide_eq_true hs_lt, hs_mod]
      simp
    have hmcs_tb : (masks c &&& smFn sym).testBit s = true := by
      rw [Nat.testBit_and, hmc, hsm_tb]; rfl
    let nc := trans c sym
    by_cases hdead : nc ≥ n
    · simp only [nc] at hdead
      simp only [hdead, ↓reduceIte, beq_iff_eq] at hall_cs
      have := congrArg (fun z => z.testBit s) hall_cs
      change (masks c &&& smFn sym).testBit s = (0 : Nat).testBit s at this
      rw [hmcs_tb, Nat.zero_testBit] at this
      exact absurd this (by decide)
    · have hnc_lt : nc < n := by omega
      simp only [nc] at hdead
      simp only [hdead, ↓reduceIte, beq_iff_eq] at hall_cs
      have hpre_eq := congrArg (fun z => z.testBit s) hall_cs
      change ((masks c &&& smFn sym) &&& _).testBit s = (masks c &&& smFn sym).testBit s at hpre_eq
      rw [Nat.testBit_and, hmcs_tb, Bool.true_and] at hpre_eq
      rw [applyButterfly_testBit hW (Nat.le_refl _) hs_lt] at hpre_eq
      have hmnc_s' := f0_sound hR x0 t hW hpre_eq
      refine ⟨nc, hnc_lt, ?_, hmnc_s'⟩
      rw [diagWordP, dfaRunP_append, hrun]
      dsimp only [nc, sym] at hnc_lt ⊢
      simp only [dfaRunP, hc, hnc_lt, ↓reduceIte]

/-! ### Exact accepted-word enumeration and integer Collatz-Wielandt bound -/

private def dfaWalkCountP (n nsym : Nat) (trans : Nat → Nat → Nat) : Nat → Nat → Nat
  | c, 0 => if c < n then 1 else 0
  | c, len + 1 =>
    if c < n then
      sumBelowM nsym fun sym =>
        let nc := trans c sym
        if nc < n then dfaWalkCountP n nsym trans nc len else 0
    else 0

private def dfaWords (n nsym : Nat) (trans : Nat → Nat → Nat) : Nat → Nat → List (List Nat)
  | c, 0 => if c < n then [[]] else []
  | c, len + 1 =>
    if c < n then
      (List.range nsym).flatMap fun sym =>
        let nc := trans c sym
        if nc < n then (dfaWords n nsym trans nc len).map (sym :: ·) else []
    else []

private theorem length_flatMap_range (m : Nat) (f : Nat → List (List Nat)) :
    ((List.range m).flatMap f).length = sumBelowM m (fun i => (f i).length) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [sumBelowM]

private theorem dfaWords_length (n nsym : Nat) (trans : Nat → Nat → Nat) (len : Nat) :
    ∀ c, (dfaWords n nsym trans c len).length = dfaWalkCountP n nsym trans c len := by
  induction len with
  | zero =>
    intro c; unfold dfaWords dfaWalkCountP; split <;> rfl
  | succ k ih =>
    intro c
    unfold dfaWords dfaWalkCountP
    split
    · rw [length_flatMap_range]
      congr 1; funext sym
      dsimp only
      split
      · rw [List.length_map, ih]
      · rfl
    · rfl

private theorem mem_dfaWords_of_run (n nsym : Nat) (trans : Nat → Nat → Nat) :
    ∀ (w : List Nat) (c : Nat),
      (∀ a ∈ w, a < nsym) →
      (dfaRunP n trans c w).isSome = true →
      w ∈ dfaWords n nsym trans c w.length
  | [], c, _, hrun => by
    unfold dfaRunP at hrun
    unfold dfaWords
    split at hrun
    · rename_i hc; simp [hc]
    · simp at hrun
  | sym :: rest, c, hlt, hrun => by
    unfold dfaRunP at hrun
    split at hrun
    · rename_i hc
      dsimp only at hrun
      split at hrun
      · rename_i hnc
        have hsym : sym < nsym := hlt sym (by simp)
        have hrest : ∀ a ∈ rest, a < nsym := fun a ha => hlt a (by simp [ha])
        have ih := mem_dfaWords_of_run n nsym trans rest (trans c sym) hrest hrun
        simp only [List.length_cons, dfaWords, hc, ↓reduceIte, List.mem_flatMap, List.mem_range]
        refine ⟨sym, hsym, ?_⟩
        simp only [hnc, ↓reduceIte, List.mem_map]
        exact ⟨rest, ih, rfl⟩
      · simp at hrun
    · simp at hrun

private theorem cw_dfa_walk_bound (n nsym p q minV C q0 : Nat)
    (trans : Nat → Nat → Nat) (v : Nat → Nat)
    (hchk : checkPerronWeights n nsym p q minV C q0 trans v = true) (len : Nat) :
    q ^ len * dfaWalkCountP n nsym trans q0 len ≤ C * p ^ len := by
  unfold checkPerronWeights at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hq0, hmin_pos⟩, hq0_le⟩, hall⟩ := hchk
  have hsum_le : ∀ (m : Nat) (f g : Nat → Nat) (M1 M2 : Nat),
      (∀ i < m, M1 * f i ≤ M2 * g i) → M1 * sumBelowM m f ≤ M2 * sumBelowM m g := by
    intro m f g M1 M2 hfg
    induction m with
    | zero => simp [sumBelowM]
    | succ r ihr =>
      simp only [sumBelowM, Nat.mul_add]
      exact Nat.add_le_add (ihr (fun i hi => hfg i (by omega))) (hfg r (by omega))
  have hmain : ∀ k c, c < n → minV * (q ^ k * dfaWalkCountP n nsym trans c k) ≤ p ^ k * v c := by
    intro k
    induction k with
    | zero =>
      intro c hc
      have hvc := (allBelowM_true_iff n _).mp hall c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc
      simp only [Nat.pow_zero, Nat.one_mul, dfaWalkCountP, hc, ↓reduceIte, Nat.mul_one]
      exact hvc.1
    | succ m ihm =>
      intro c hc
      have hvc := (allBelowM_true_iff n _).mp hall c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc
      simp only [dfaWalkCountP, hc, ↓reduceIte]
      have hfold := hsum_le nsym
        (fun sym => let nc := trans c sym; if nc < n then dfaWalkCountP n nsym trans nc m else 0)
        (fun sym => let nc := trans c sym; if nc < n then v nc else 0)
        (minV * q ^ m) (p ^ m)
        (fun sym _ => by
          dsimp only
          split
          · rename_i hnc
            rw [Nat.mul_assoc]; exact ihm _ hnc
          · simp)
      have hq_mul := Nat.mul_le_mul_left q hfold
      have hp_mul := Nat.mul_le_mul_left (p ^ m) hvc.2
      have hL : minV * (q ^ (m + 1) * sumBelowM nsym fun sym =>
            if trans c sym < n then dfaWalkCountP n nsym trans (trans c sym) m else 0) =
          q * (minV * q ^ m * sumBelowM nsym fun sym =>
            if trans c sym < n then dfaWalkCountP n nsym trans (trans c sym) m else 0) := by
        rw [Nat.pow_succ]; ac_rfl
      have hM : q * (p ^ m * sumBelowM nsym fun sym =>
            if trans c sym < n then v (trans c sym) else 0) =
          p ^ m * (q * sumBelowM nsym fun sym =>
            if trans c sym < n then v (trans c sym) else 0) := by ac_rfl
      have hR : p ^ m * (p * v c) = p ^ (m + 1) * v c := by rw [Nat.pow_succ]; ac_rfl
      rw [hL, ← hR]
      exact Nat.le_trans hq_mul (hM ▸ hp_mul)
  have h1 := hmain len q0 hq0
  have h2 : p ^ len * v q0 ≤ p ^ len * (C * minV) := Nat.mul_le_mul_left (p ^ len) hq0_le
  have h3 : minV * (q ^ len * dfaWalkCountP n nsym trans q0 len) ≤ minV * (C * p ^ len) := by
    have hcomm : p ^ len * (C * minV) = minV * (C * p ^ len) := by ac_rfl
    exact Nat.le_trans h1 (hcomm ▸ h2)
  exact Nat.le_of_mul_le_mul_left h3 hmin_pos

/-! ### Bridges to `singleDiagWord`, `Realizable`, `pairDiagWord`, and `pairReading` -/

private def decodeSingleWord (w : List Nat) : List Bool :=
  w.map (fun s => s % 2 == 1)

private def decodePairWord (w : List Nat) : List (Bool × Bool) :=
  w.map (fun s => (s % 2 == 1, (s / 2) % 2 == 1))

private theorem singleDiagWord_length (X : Nat → Int → Bool) (x0 : Int) (m : Nat) :
    (singleDiagWord X x0 m).length = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [singleDiagWord, ih]

private theorem pairDiagWord_length (X : Nat → Int → Bool) (x0 : Int) (m : Nat) :
    (pairDiagWord X x0 m).length = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [pairDiagWord, ih]

private theorem decodeSingleWord_diagWordP (X : Nat → Int → Bool) (x0 : Int) (n : Nat) :
    decodeSingleWord (diagWordP X x0 1 n) = singleDiagWord X x0 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold decodeSingleWord at ih ⊢
    simp only [diagWordP, singleDiagWord, List.map_append, List.map_cons, List.map_nil]
    rw [ih]
    congr 2
    simp only [diagSymP, packBitsP, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Int.natCast_zero, Int.add_zero]
    cases X k (x0 + (k : Int)) <;> rfl

private theorem decodePairWord_diagWordP (X : Nat → Int → Bool) (x0 : Int) (n : Nat) :
    decodePairWord (diagWordP X x0 2 n) = pairDiagWord X x0 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold decodePairWord at ih ⊢
    simp only [diagWordP, pairDiagWord, List.map_append, List.map_cons, List.map_nil]
    rw [ih]
    congr 2
    simp only [diagSymP, packBitsP, Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.zero_add,
               Int.natCast_zero, Int.natCast_one, Int.add_zero]
    cases X k (x0 + (k : Int)) <;> cases X k (x0 + (k : Int) + 1) <;> rfl

private theorem isR30_evol_shift (x : Int → Bool) (s : Nat) :
    IsR30 (fun t q => evol x (s + t) q) := by
  intro t q
  show evol x (s + (t + 1)) q = rule (evol x (s + t) (q - 1)) (evol x (s + t) q) (evol x (s + t) (q + 1))
  rw [show s + (t + 1) = (s + t) + 1 by omega]
  rfl

private theorem realizable_eq_singleDiagWord {w : List Bool} (hw : Realizable w) :
    ∃ X x0, IsR30 X ∧ w = singleDiagWord X x0 w.length := by
  obtain ⟨x, p, s, hr⟩ := hw
  refine ⟨fun t q => evol x (s + t) q, p + (s : Int), isR30_evol_shift x s, ?_⟩
  have hlen : (singleDiagWord (fun t q => evol x (s + t) q) (p + (s : Int)) w.length).length = w.length :=
    singleDiagWord_length _ _ _
  have hget : ∀ (Z : Nat → Int → Bool) (a : Int) (m t : Nat), t < m →
      (singleDiagWord Z a m).getD t false = Z t (a + (t : Int)) := by
    intro Z a m
    induction m with
    | zero => intro t ht; omega
    | succ k ih =>
      intro t ht
      simp only [singleDiagWord]
      have hlenk : (singleDiagWord Z a k).length = k := singleDiagWord_length Z a k
      by_cases htk : t < k
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : t < (singleDiagWord Z a k).length)]
        exact ih t htk
      · have hte : t = k := by omega
        subst hte
        simp [List.getD_eq_getElem?_getD, hlenk]
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have h1 : w[i] = w.getD i false := by simp [List.getD_eq_getElem?_getD, hi1]
  have h2 : (singleDiagWord (fun t q => evol x (s + t) q) (p + (s : Int)) w.length)[i] =
      (singleDiagWord (fun t q => evol x (s + t) q) (p + (s : Int)) w.length).getD i false := by
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [h1, h2, ← hr i hi1, hget _ _ w.length i hi1]
  unfold diag
  congr 1; omega

private theorem pairReading_eq_pairDiagWord (x : Int → Bool) (p : Int) (s n : Nat) :
    pairReading x p s n = pairDiagWord (fun t q => evol x (s + t) q) (p + (s : Int)) n := by
  have hlen1 : (pairReading x p s n).length = n := by
    unfold pairReading; exact Rule30LightSpeedEntropy.length_pr _ _ _ _
  have hlen2 : (pairDiagWord (fun t q => evol x (s + t) q) (p + (s : Int)) n).length = n :=
    pairDiagWord_length _ _ _
  have hget1 : ∀ m s' i, i < m →
      (pairReading x p s' m).getD i (false, false) = (diag x p (s' + i), diag x (p + 1) (s' + i)) := by
    intro m
    induction m with
    | zero => intro _ _ hi; omega
    | succ k ih =>
      intro s' i hi
      rw [Rule30LightSpeedEntropy.pairReading_succ]
      cases i with
      | zero => simp
      | succ r =>
        have h := ih (s' + 1) r (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 r] using h
  have hget2 : ∀ (Z : Nat → Int → Bool) (a : Int) (m i : Nat), i < m →
      (pairDiagWord Z a m).getD i (false, false) = (Z i (a + (i : Int)), Z i (a + (i : Int) + 1)) := by
    intro Z a m
    induction m with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      simp only [pairDiagWord]
      have hlenk : (pairDiagWord Z a k).length = k := pairDiagWord_length Z a k
      by_cases hik : i < k
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < (pairDiagWord Z a k).length)]
        exact ih i hik
      · have hie : i = k := by omega
        subst hie
        simp [List.getD_eq_getElem?_getD, hlenk]
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have h1 : (pairReading x p s n)[i] = (pairReading x p s n).getD i (false, false) := by
    simp [List.getD_eq_getElem?_getD, hi1]
  have h2 : (pairDiagWord (fun t q => evol x (s + t) q) (p + (s : Int)) n)[i] =
      (pairDiagWord (fun t q => evol x (s + t) q) (p + (s : Int)) n).getD i (false, false) := by
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [h1, h2, hget1 n s i (by omega), hget2 _ _ n i (by omega)]
  unfold diag
  congr 1 <;> congr 1 <;> omega

/-! ### Headline 1 and Headline 2: Parameterized single and pair diagonal cover theorems -/

/-- Variable-width single right-diagonal cover theorem: for any `W ≥ 3`, state count `n`, start
state `q0`, integer Perron parameters `(p, q, minV, C)`, and functions `(trans, masks, v)` passing
`checkMaskAutomaton W 1 n q0 trans masks` and `checkPerronWeights n 2 p q minV C q0 trans v`,
every length `len : Nat` admits a list `l` with `q ^ len * l.length ≤ C * p ^ len` covering
`singleDiagWord X x0 len` for every `IsR30 X` and `x0 : Int`, and every
`Rule30DiagonalWords.Realizable` word of length `len`. -/
theorem single_diag_cover_of_mask_automaton (W n q0 p q minV C : Nat)
    (trans : Nat → Nat → Nat) (masks v : Nat → Nat)
    (hW : 3 ≤ W)
    (hbm : checkMaskAutomaton W 1 n q0 trans masks = true)
    (hcw : checkPerronWeights n 2 p q minV C q0 trans v = true)
    (len : Nat) :
    ∃ l : List (List Bool),
      q ^ len * l.length ≤ C * p ^ len ∧
      (∀ X, IsR30 X → ∀ x0, singleDiagWord X x0 len ∈ l) ∧
      (∀ w, Realizable w → w.length = len → w ∈ l) := by
  refine ⟨(dfaWords n 2 trans q0 len).map decodeSingleWord, ?_, ?_, ?_⟩
  · rw [List.length_map, dfaWords_length]
    exact cw_dfa_walk_bound n 2 p q minV C q0 trans v hcw len
  · intro X hR x0
    obtain ⟨c, _, hrun, _⟩ := bitmask_dfa_sound W 1 n q0 trans masks hW (by decide) (by decide) (by omega) hbm X hR x0 len
    have hmem := mem_dfaWords_of_run n 2 trans (diagWordP X x0 1 len) q0
      (diagWordP_mem_lt X x0 1 len) (by rw [hrun]; rfl)
    rw [diagWordP_length] at hmem
    exact List.mem_map.mpr ⟨_, hmem, decodeSingleWord_diagWordP X x0 len⟩
  · intro w hw hl
    obtain ⟨X, x0, hR, hweq⟩ := realizable_eq_singleDiagWord hw
    rw [hweq, hl]
    obtain ⟨c, _, hrun, _⟩ := bitmask_dfa_sound W 1 n q0 trans masks hW (by decide) (by decide) (by omega) hbm X hR x0 len
    have hmem := mem_dfaWords_of_run n 2 trans (diagWordP X x0 1 len) q0
      (diagWordP_mem_lt X x0 1 len) (by rw [hrun]; rfl)
    rw [diagWordP_length] at hmem
    exact List.mem_map.mpr ⟨_, hmem, decodeSingleWord_diagWordP X x0 len⟩

/-- Variable-width adjacent pair-diagonal cover theorem: for any `W ≥ 3`, state count `n`, start
state `q0`, integer Perron parameters `(p, q, minV, C)`, and functions `(trans, masks, v)` passing
`checkMaskAutomaton W 2 n q0 trans masks` and `checkPerronWeights n 4 p q minV C q0 trans v`,
every length `len : Nat` admits a list `l` with `q ^ len * l.length ≤ C * p ^ len` covering
`pairDiagWord X x0 len` for every `IsR30 X` and `x0 : Int`, and every
`Rule30LightSpeedEntropy.pairReading x p0 s len`. -/
theorem pair_diag_cover_of_mask_automaton (W n q0 p q minV C : Nat)
    (trans : Nat → Nat → Nat) (masks v : Nat → Nat)
    (hW : 3 ≤ W)
    (hbm : checkMaskAutomaton W 2 n q0 trans masks = true)
    (hcw : checkPerronWeights n 4 p q minV C q0 trans v = true)
    (len : Nat) :
    ∃ l : List (List (Bool × Bool)),
      q ^ len * l.length ≤ C * p ^ len ∧
      (∀ X, IsR30 X → ∀ x0, pairDiagWord X x0 len ∈ l) ∧
      (∀ x p0 s, pairReading x p0 s len ∈ l) := by
  refine ⟨(dfaWords n 4 trans q0 len).map decodePairWord, ?_, ?_, ?_⟩
  · rw [List.length_map, dfaWords_length]
    exact cw_dfa_walk_bound n 4 p q minV C q0 trans v hcw len
  · intro X hR x0
    obtain ⟨c, _, hrun, _⟩ := bitmask_dfa_sound W 2 n q0 trans masks hW (by decide) (by decide) (by omega) hbm X hR x0 len
    have hmem := mem_dfaWords_of_run n 4 trans (diagWordP X x0 2 len) q0
      (diagWordP_mem_lt X x0 2 len) (by rw [hrun]; rfl)
    rw [diagWordP_length] at hmem
    exact List.mem_map.mpr ⟨_, hmem, decodePairWord_diagWordP X x0 len⟩
  · intro x p0 s
    rw [pairReading_eq_pairDiagWord]
    obtain ⟨c, _, hrun, _⟩ := bitmask_dfa_sound W 2 n q0 trans masks hW (by decide) (by decide) (by omega) hbm
      (fun t q => evol x (s + t) q) (isR30_evol_shift x s) (p0 + (s : Int)) len
    have hmem := mem_dfaWords_of_run n 4 trans (diagWordP _ (p0 + (s : Int)) 2 len) q0
      (diagWordP_mem_lt _ _ 2 len) (by rw [hrun]; rfl)
    rw [diagWordP_length] at hmem
    exact List.mem_map.mpr ⟨_, hmem, decodePairWord_diagWordP _ _ len⟩

/-! ### Concrete width-10 certified cover bounds -/

/-- Concrete width-10 single right-diagonal cover bound: using the 289-state certificate in
`Rule30Certificates.LightSpeedMaskCertificates` (checked by `decide +kernel`), every length
`len : Nat` admits a list `l` with `100 ^ len * l.length ≤ 7 * 176 ^ len` covering
`singleDiagWord X x0 len` for all `IsR30 X` and `x0 : Int`, and every
`Rule30DiagonalWords.Realizable` word of length `len`. -/
theorem single_diag_cover_176 (len : Nat) :
    ∃ l : List (List Bool),
      100 ^ len * l.length ≤ 7 * 176 ^ len ∧
      (∀ X, IsR30 X → ∀ x0, singleDiagWord X x0 len ∈ l) ∧
      (∀ w, Realizable w → w.length = len → w ∈ l) :=
  single_diag_cover_of_mask_automaton
    LightSpeedMaskCerts.d10OneW LightSpeedMaskCerts.d10OneN LightSpeedMaskCerts.d10OneQ0
    LightSpeedMaskCerts.d10OneP LightSpeedMaskCerts.d10OneQ LightSpeedMaskCerts.d10OneMinV
    LightSpeedMaskCerts.d10OneC
    (LightSpeedMaskCerts.unpackTrans LightSpeedMaskCerts.d10OneTrans 2)
    (LightSpeedMaskCerts.maskTreeGet LightSpeedMaskCerts.d10OneTree LightSpeedMaskCerts.d10OneN)
    (LightSpeedMaskCerts.unpackWeight LightSpeedMaskCerts.d10OneV)
    (by decide) LightSpeedMaskCerts.d10One_mask_ok LightSpeedMaskCerts.d10One_weights_ok len

/-- Concrete width-10 adjacent pair-diagonal cover bound: using the 299-state certificate in
`Rule30Certificates.LightSpeedMaskCertificates` (checked by `decide +kernel`), every length
`len : Nat` admits a list `l` with `1000 ^ len * l.length ≤ 14 * 1908 ^ len` covering
`pairDiagWord X x0 len` for all `IsR30 X` and `x0 : Int`, and every
`Rule30LightSpeedEntropy.pairReading x p0 s len`. -/
theorem pair_diag_cover_1908 (len : Nat) :
    ∃ l : List (List (Bool × Bool)),
      1000 ^ len * l.length ≤ 14 * 1908 ^ len ∧
      (∀ X, IsR30 X → ∀ x0, pairDiagWord X x0 len ∈ l) ∧
      (∀ x p0 s, pairReading x p0 s len ∈ l) :=
  pair_diag_cover_of_mask_automaton
    LightSpeedMaskCerts.d10TwoW LightSpeedMaskCerts.d10TwoN LightSpeedMaskCerts.d10TwoQ0
    LightSpeedMaskCerts.d10TwoP LightSpeedMaskCerts.d10TwoQ LightSpeedMaskCerts.d10TwoMinV
    LightSpeedMaskCerts.d10TwoC
    (LightSpeedMaskCerts.unpackTrans LightSpeedMaskCerts.d10TwoTrans 4)
    (LightSpeedMaskCerts.maskTreeGet LightSpeedMaskCerts.d10TwoTree LightSpeedMaskCerts.d10TwoN)
    (LightSpeedMaskCerts.unpackWeight LightSpeedMaskCerts.d10TwoV)
    (by decide) LightSpeedMaskCerts.d10Two_mask_ok LightSpeedMaskCerts.d10Two_weights_ok len

/-! ### Headline 5: Forward and backward pair-diagonal reconstruction and cover transfers -/

private theorem pairDiagWord_getD (X : Nat → Int → Bool) (x0 : Int) (d t : Nat) (ht : t < d) :
    (pairDiagWord X x0 d).getD t (false, false) =
      (X t (x0 + (t : Int)), X t (x0 + (t : Int) + 1)) := by
  induction d with
  | zero => omega
  | succ k ih =>
    simp only [pairDiagWord]
    have hlen : (pairDiagWord X x0 k).length = k := pairDiagWord_length X x0 k
    by_cases htk : t < k
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : t < (pairDiagWord X x0 k).length)]
      exact ih htk
    · have hte : t = k := by omega
      subst hte
      simp [List.getD_eq_getElem?_getD, hlen]

private def fwdDiag (w : List (Bool × Bool)) : Nat → Nat → Bool
  | 0, t => (w.getD t (false, false)).2
  | 1, t => (w.getD t (false, false)).1
  | _ + 2, 0 => false
  | u + 2, t + 1 =>
    fwdDiag w (u + 2) t ^^ (fwdDiag w (u + 1) t || fwdDiag w u t)

private theorem fwdDiag_eq (d : Nat) (X : Nat → Int → Bool)
    (hR : IsR30 X) (hL : WhiteLeftHalf X) :
    ∀ k t, (k < 2 → t < d) → (2 ≤ k → t ≤ d) →
      fwdDiag (pairDiagWord X 0 d) k t = X t ((t : Int) + 1 - (k : Int)) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro t hk1 hk2
    match k with
    | 0 =>
      simp only [fwdDiag]
      rw [pairDiagWord_getD X 0 d t (hk1 (by omega))]
      congr 1; simp
    | 1 =>
      simp only [fwdDiag]
      rw [pairDiagWord_getD X 0 d t (hk1 (by omega))]
      congr 1; simp
    | u + 2 =>
      induction t with
      | zero =>
        simp only [fwdDiag]
        exact (hL (((0 : Nat) : Int) + 1 - ((u + 2 : Nat) : Int)) (by omega)).symm
      | succ r ihr =>
        simp only [fwdDiag]
        have hr_le : r ≤ d := by have := hk2 (by omega); omega
        have hr_lt : r < d := by have := hk2 (by omega); omega
        have e0 := ihr (fun h => by omega) (fun _ => hr_le)
        have e1 := ih (u + 1) (by omega) r (fun _ => hr_lt) (fun _ => hr_le)
        have e2 := ih u (by omega) r (fun _ => hr_lt) (fun _ => hr_le)
        rw [e0, e1, e2, hR r (((r + 1 : Nat) : Int) + 1 - ((u + 2 : Nat) : Int))]
        have p0 : ((r + 1 : Nat) : Int) + 1 - ((u + 2 : Nat) : Int) - 1 = (r : Int) + 1 - ((u + 2 : Nat) : Int) := by omega
        have p2 : ((r + 1 : Nat) : Int) + 1 - ((u + 2 : Nat) : Int) + 1 = (r : Int) + 1 - (u : Int) := by omega
        have p1 : ((r + 1 : Nat) : Int) + 1 - ((u + 2 : Nat) : Int) = (r : Int) + 1 - ((u + 1 : Nat) : Int) := by omega
        rw [p0, p2, p1]; rfl

private def bwdDiag (d : Nat) (y0 : Int → Bool) (w : List (Bool × Bool)) : Nat → Nat → Bool
  | 0, m => (w.getD (d - m) (false, false)).2
  | 1, m => (w.getD (d - m) (false, false)).1
  | u + 2, 0 => y0 ((d : Int) + 1 - ((u + 2 : Nat) : Int))
  | u + 2, m + 1 =>
    bwdDiag d y0 w (u + 2) m ^^ (bwdDiag d y0 w (u + 1) (m + 1) || bwdDiag d y0 w u (m + 1))

private theorem bwdDiag_eq (d : Nat) (y0 : Int → Bool) (X : Nat → Int → Bool)
    (hR : IsR30 X) (htop : ∀ x : Int, x < (d : Int) → X d x = y0 x) :
    ∀ k m, (k < 2 → 1 ≤ m ∧ m ≤ d) → (2 ≤ k → m ≤ d) →
      bwdDiag d y0 (pairDiagWord X 0 d) k m = X (d - m) (((d - m : Nat) : Int) + 1 - (k : Int)) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro m hk1 hk2
    match k with
    | 0 =>
      simp only [bwdDiag]
      have hm := hk1 (by omega)
      rw [pairDiagWord_getD X 0 d (d - m) (by omega)]
      congr 1; simp
    | 1 =>
      simp only [bwdDiag]
      have hm := hk1 (by omega)
      rw [pairDiagWord_getD X 0 d (d - m) (by omega)]
      congr 1; simp
    | u + 2 =>
      induction m with
      | zero =>
        simp only [bwdDiag, Nat.sub_zero]
        exact (htop ((d : Int) + 1 - ((u + 2 : Nat) : Int)) (by omega)).symm
      | succ r ihr =>
        simp only [bwdDiag]
        have hr1_le : r + 1 ≤ d := hk2 (by omega)
        have hr_le : r ≤ d := by omega
        have e0 := ihr (fun h => by omega) (fun _ => hr_le)
        have e1 := ih (u + 1) (by omega) (r + 1) (fun _ => ⟨by omega, hr1_le⟩) (fun _ => hr1_le)
        have e2 := ih u (by omega) (r + 1) (fun _ => ⟨by omega, hr1_le⟩) (fun _ => hr1_le)
        rw [e0, e1, e2]
        let t := d - (r + 1)
        have ht1 : t + 1 = d - r := by omega
        have hstep := hR t (((t + 1 : Nat) : Int) + 1 - ((u + 2 : Nat) : Int))
        have p0 : ((t + 1 : Nat) : Int) + 1 - ((u + 2 : Nat) : Int) - 1 = (t : Int) + 1 - ((u + 2 : Nat) : Int) := by omega
        have p2 : ((t + 1 : Nat) : Int) + 1 - ((u + 2 : Nat) : Int) + 1 = (t : Int) + 1 - (u : Int) := by omega
        have p1 : ((t + 1 : Nat) : Int) + 1 - ((u + 2 : Nat) : Int) = (t : Int) + 1 - ((u + 1 : Nat) : Int) := by omega
        rw [p0, p2, p1] at hstep
        have hxor : ∀ a b : Bool, ((a ^^ b) ^^ b) = a := by decide
        have hstep' : X (d - r) (((d - r : Nat) : Int) + 1 - ((u + 2 : Nat) : Int)) =
            (X t ((t : Int) + 1 - ((u + 2 : Nat) : Int)) ^^
              (X t ((t : Int) + 1 - ((u + 1 : Nat) : Int)) || X t ((t : Int) + 1 - (u : Int)))) := by
          have h1 : (((d - r : Nat) : Int) + 1 - ((u + 2 : Nat) : Int)) = (t : Int) + 1 - ((u + 1 : Nat) : Int) := by omega
          rw [h1, ← ht1]; exact hstep
        rw [hstep']
        exact hxor _ _

private def sliceFromFn (f : Int → Bool) (x0 : Int) : Nat → List Bool
  | 0 => []
  | k + 1 => f x0 :: sliceFromFn f (x0 + 1) k

private theorem rowSlice_eq_sliceFromFn (X : Nat → Int → Bool) (t : Nat) (f : Int → Bool)
    (x0 : Int) (k : Nat) (heq : ∀ x, x0 ≤ x → x < x0 + (k : Int) → X t x = f x) :
    rowSlice X t x0 k = sliceFromFn f x0 k := by
  induction k generalizing x0 with
  | zero => rfl
  | succ r ih =>
    simp only [rowSlice, sliceFromFn]
    rw [heq x0 (by omega) (by omega), ih (x0 + 1) (fun x h1 h2 => heq x (by omega) (by omega))]

/-- Forward and backward half-line reconstruction and cover transfers from `pairDiagWord X 0 d`:
1. Forward uniqueness under `WhiteLeftHalf`: if `IsR30 X`, `IsR30 Y`, `WhiteLeftHalf X`,
   `WhiteLeftHalf Y`, and `pairDiagWord X 0 d = pairDiagWord Y 0 d`, then `X d x = Y d x` for
   every `x < d`.
2. Forward cone cover transfer: any finite list `lp` covering `pairDiagWord X 0 d` across all
   `IsR30 X` with `WhiteLeftHalf X` lifts to a list `l` with `l.length ≤ lp.length` covering
   `rowSlice X d (-d) (2 * d)`.
3. Backward uniqueness without any white-left assumption: if `IsR30 X`, `IsR30 Y`,
   `∀ x < d, X d x = Y d x`, and `pairDiagWord X 0 d = pairDiagWord Y 0 d`, then `X 0 x = Y 0 x`
   for every `x < 0`.
4. Backward slice cover transfer without any white-left assumption: for every target `y0` and
   width `M : Nat`, any finite list `lp` covering `pairDiagWord X 0 d` across all `IsR30 X`
   matching `y0` on `x < d` at time `d` lifts to a list `l` with `l.length ≤ lp.length` covering
   `rowSlice X 0 (-M) M`. -/
theorem pair_diag_forward_and_backward_reconstruction_and_covers :
    (∀ (d : Nat) X Y, IsR30 X → IsR30 Y → WhiteLeftHalf X → WhiteLeftHalf Y →
      pairDiagWord X 0 d = pairDiagWord Y 0 d → ∀ x : Int, x < (d : Int) → X d x = Y d x) ∧
    (∀ (d : Nat) (lp : List (List (Bool × Bool))),
      (∀ X, IsR30 X → WhiteLeftHalf X → pairDiagWord X 0 d ∈ lp) →
      ∃ l : List (List Bool), l.length ≤ lp.length ∧
        ∀ X, IsR30 X → WhiteLeftHalf X → rowSlice X d (-(d : Int)) (2 * d) ∈ l) ∧
    (∀ (d : Nat) X Y, IsR30 X → IsR30 Y →
      (∀ x : Int, x < (d : Int) → X d x = Y d x) →
      pairDiagWord X 0 d = pairDiagWord Y 0 d → ∀ x : Int, x < 0 → X 0 x = Y 0 x) ∧
    (∀ (d M : Nat) (y0 : Int → Bool) (lp : List (List (Bool × Bool))),
      (∀ X, IsR30 X → (∀ x : Int, x < (d : Int) → X d x = y0 x) → pairDiagWord X 0 d ∈ lp) →
      ∃ l : List (List Bool), l.length ≤ lp.length ∧
        ∀ X, IsR30 X → (∀ x : Int, x < (d : Int) → X d x = y0 x) →
          rowSlice X 0 (-(M : Int)) M ∈ l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d X Y hRX hRY hLX hLY hpair x hx
    let k := ((d : Int) + 1 - x).toNat
    have hk : 2 ≤ k := by omega
    have hxeq : (d : Int) + 1 - (k : Int) = x := by omega
    have hX := fwdDiag_eq d X hRX hLX k d (fun h => by omega) (fun _ => Nat.le_refl d)
    have hY := fwdDiag_eq d Y hRY hLY k d (fun h => by omega) (fun _ => Nat.le_refl d)
    rw [hxeq] at hX hY
    rw [← hX, ← hY, hpair]
  · intro d lp hcov
    let recon : List (Bool × Bool) → List Bool := fun w =>
      sliceFromFn (fun x => fwdDiag w ((d : Int) + 1 - x).toNat d) (-(d : Int)) (2 * d)
    refine ⟨lp.map recon, ?_, ?_⟩
    · rw [List.length_map]; exact Nat.le_refl _
    · intro X hRX hLX
      refine List.mem_map.mpr ⟨pairDiagWord X 0 d, hcov X hRX hLX, ?_⟩
      dsimp only [recon]
      symm
      apply rowSlice_eq_sliceFromFn
      intro x hx1 hx2
      have hk : 2 ≤ ((d : Int) + 1 - x).toNat := by omega
      have hxeq : (d : Int) + 1 - ((((d : Int) + 1 - x).toNat) : Int) = x := by omega
      have hX := fwdDiag_eq d X hRX hLX ((d : Int) + 1 - x).toNat d (fun h => by omega) (fun _ => Nat.le_refl d)
      rw [hxeq] at hX
      exact hX.symm
  · intro d X Y hRX hRY htop hpair x hx
    let k := (1 - x).toNat
    have hk : 2 ≤ k := by omega
    have hxeq : (((d - d : Nat) : Int) + 1 - (k : Int)) = x := by omega
    have hX := bwdDiag_eq d (Y d) X hRX htop k d (fun h => by omega) (fun _ => Nat.le_refl d)
    have hY := bwdDiag_eq d (Y d) Y hRY (fun _ _ => rfl) k d (fun h => by omega) (fun _ => Nat.le_refl d)
    rw [hxeq, Nat.sub_self] at hX hY
    rw [← hX, ← hY, hpair]
  · intro d M y0 lp hcov
    let recon : List (Bool × Bool) → List Bool := fun w =>
      sliceFromFn (fun x => bwdDiag d y0 w (1 - x).toNat d) (-(M : Int)) M
    refine ⟨lp.map recon, ?_, ?_⟩
    · rw [List.length_map]; exact Nat.le_refl _
    · intro X hRX htop
      refine List.mem_map.mpr ⟨pairDiagWord X 0 d, hcov X hRX htop, ?_⟩
      dsimp only [recon]
      symm
      apply rowSlice_eq_sliceFromFn
      intro x hx1 hx2
      have hk : 2 ≤ (1 - x).toNat := by omega
      have hxeq : (((d - d : Nat) : Int) + 1 - (((1 - x).toNat) : Int)) = x := by omega
      have hX := bwdDiag_eq d y0 X hRX htop (1 - x).toNat d (fun h => by omega) (fun _ => Nat.le_refl d)
      rw [hxeq, Nat.sub_self] at hX
      exact hX.symm

end Ruliology.CellularAutomata.Rule30LightSpeedMaskEngine
