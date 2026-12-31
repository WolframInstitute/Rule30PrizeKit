module
public import Ruliology.CellularAutomata.Rule30RunEnvelopes
/-!
# Bit-parallel images for strip-envelope checks

Ported from Rule30WhiteEndNine, with the same generic fimage and fimage_mem proof.
One sweep updates every member of a strip set at once; fcovers_sound returns the
ordinary strip image inclusion consumed by the existing envelope/pumping proofs.
Thus this is a faster checker for the same transitions, with no new assumption.
The original sparse checker remains available for arbitrary predicates.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FastImage
open Rule30Jen Rule30Prize Rule30MaskedJen Rule30StripCertificates Rule30RunEnvelopes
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

/-- The indices below `2 ^ K` whose bit `k` is white. -/
def off (K k : Nat) : Nat := fullSet K ^^^ bm k K

/-- Where the left neighbour of cell `k` is black, among the indices of `off K k`. -/
def leftOn (K : Nat) (a : Bool) (k : Nat) : Nat :=
  match k with
  | 0 => if a then off K 0 else 0
  | j + 1 => off K (j + 1) &&& bm j K

theorem testBit_off {K k x : Nat} (hx : x < 2 ^ K) : (off K k).testBit x = !x.testBit k := by
  unfold off; rw [Nat.testBit_xor, testBit_fullSet, testBit_bm]; simp [hx]

theorem testBit_leftOn {K k x : Nat} {a : Bool} (hx : x < 2 ^ K) (hk : x.testBit k = false) :
    (leftOn K a k).testBit x = if k = 0 then a else x.testBit (k - 1) := by
  unfold leftOn
  cases k with
  | zero => cases a <;> simp [testBit_off hx, hk]
  | succ j => simp [Nat.testBit_and, testBit_off hx, hk, testBit_bm, hx]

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


/-- Test an inclusion using a bit-parallel overapproximation of all successors. -/
def fcovers (K : Nat) (a : Bool) (A B : Nat) : Bool :=
  fimage K a A &&& B == fimage K a A

/-- Soundness with respect to the existing strip image (all widths and both boundary values). -/
theorem fcovers_sound {K : Nat} {a : Bool} {A B : Nat}
    (hc : fcovers K a A B = true) : Sub (image K a A) B := by
  have he : fimage K a A &&& B = fimage K a A := by simpa [fcovers] using hc
  apply imageAux_forall K a A (fun y => B.testBit y = true) _ (2^K) (by omega)
  intro s hs hm z
  have hf := fimage_mem (a := a) hs hm z
  have hb := congrArg (fun n : Nat => n.testBit (stripStep K a z s)) he
  rw [Nat.testBit_and, hf, Bool.true_and] at hb
  exact hb

/-! ## Fundamental inclusions `Sub (image K a S) (fimage K a S)` and `Sub (fimage K a S) (fullSet K)`, and `fcovers` equivalence -/

/-- **Fundamental Inclusions for `fimage` and Exact `fcovers` Equivalence (`image_sub_fimage_and_fcovers_iff_sub`).** -/
theorem image_sub_fimage_and_fcovers_iff_sub (K : Nat) (a : Bool) (S A B : Nat) :
    Sub (image K a S) (fimage K a S) ∧
    Sub (fimage K a S) (fullSet K) ∧
    (fcovers K a A B = true ↔ Sub (fimage K a A) B) := by
  refine ⟨?_, fun s hs => ?_, ⟨fun hc s hs => ?_, fun h => ?_⟩⟩
  · apply imageAux_forall K a S (fun y => (fimage K a S).testBit y = true) _ (2 ^ K) (by omega)
    intro s hs hm z
    exact fimage_mem hs hm z
  · unfold fimage at hs
    simp only [Nat.testBit_and, Bool.and_eq_true] at hs
    exact hs.2
  · have he : fimage K a A &&& B = fimage K a A := by simpa [fcovers] using hc
    have hbit := congrArg (fun n : Nat => n.testBit s) he
    rw [Nat.testBit_and, hs, Bool.true_and] at hbit
    exact hbit
  · simp only [fcovers, beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hf : (fimage K a A).testBit i
    · simp
    · simp [h i hf]

/-! ## Exact Equality `fimage = image` and Bitwise Union Linearity -/

private theorem add_two_pow_testBit_self (s y : Nat) :
    (2 ^ s + y).testBit s = !y.testBit s := by
  cases hys : y.testBit s with
  | false =>
    rw [Nat.add_comm, ← xor_two_pow_eq_add s y hys, Nat.testBit_xor, Nat.testBit_two_pow_self, hys]
    rfl
  | true =>
    let z := y ^^^ 2 ^ s
    have hzs : z.testBit s = false := by
      simp [z, Nat.testBit_xor, Nat.testBit_two_pow_self, hys]
    have hzy : z + 2 ^ s = y := by
      rw [← xor_two_pow_eq_add s z hzs]
      simp [z, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hsum : 2 ^ s + y = z + 2 ^ (s + 1) := by
      rw [← hzy, Nat.pow_succ]; omega
    have t1 := Nat.testBit_mod_two_pow (z + 2 ^ (s + 1)) (s + 1) s
    have t2 := Nat.testBit_mod_two_pow z (s + 1) s
    simp only [show s < s + 1 by omega, decide_true, Bool.true_and] at t1 t2
    have hmod : (z + 2 ^ (s + 1)) % 2 ^ (s + 1) = z % 2 ^ (s + 1) := Nat.add_mod_right z (2 ^ (s + 1))
    rw [hsum, ← t1, hmod, t2, hzs]
    rfl

private theorem of_shr_true {A s y : Nat}
    (hsh : (A >>> 2 ^ s).testBit y = true)
    (hbit : (2 ^ s + y).testBit s = true) :
    y.testBit s = false ∧ A.testBit (y ^^^ 2 ^ s) = true := by
  rw [Nat.testBit_shiftRight] at hsh
  have hy : y.testBit s = false := by
    have h := add_two_pow_testBit_self s y
    rw [hbit] at h
    cases hys : y.testBit s
    · rfl
    · rw [hys] at h; cases h
  have hxor : y ^^^ 2 ^ s = 2 ^ s + y := by
    rw [xor_two_pow_eq_add s y hy, Nat.add_comm]
  exact ⟨hy, hxor.symm ▸ hsh⟩

private theorem of_shl_false {A s y : Nat}
    (hsh : (A <<< 2 ^ s).testBit y = true)
    (hbit : (y - 2 ^ s).testBit s = false) :
    y.testBit s = true ∧ A.testBit (y ^^^ 2 ^ s) = true := by
  rw [Nat.testBit_shiftLeft] at hsh
  obtain ⟨hle, hA⟩ := Bool.and_eq_true_iff.mp hsh
  have hle' : 2 ^ s ≤ y := of_decide_eq_true hle
  have heq : (y - 2 ^ s) ^^^ 2 ^ s = y := by
    rw [xor_two_pow_eq_add s (y - 2 ^ s) hbit]
    omega
  have hy : y.testBit s = true := by
    rw [← heq, Nat.testBit_xor, Nat.testBit_two_pow_self, hbit]
    rfl
  have hx : ((y - 2 ^ s) ^^^ 2 ^ s) ^^^ 2 ^ s = y - 2 ^ s := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [heq] at hx
  exact ⟨hy, hx.symm ▸ hA⟩

private theorem not_bm_info {n s z : Nat} (hz : (fullSet n ^^^ bm s n).testBit z = true) :
    z < 2 ^ n ∧ z.testBit s = false := by
  rw [Nat.testBit_xor, testBit_fullSet, testBit_bm] at hz
  by_cases hzn : z < 2 ^ n
  · cases hzs : z.testBit s <;> simp [hzn, hzs] at hz ⊢
  · simp [hzn] at hz

private theorem bm_info {n s z : Nat} (hz : (bm s n).testBit z = true) :
    z < 2 ^ n ∧ z.testBit s = true := by
  rw [testBit_bm] at hz
  by_cases hzn : z < 2 ^ n
  · cases hzs : z.testBit s <;> simp [hzn, hzs] at hz ⊢
  · simp [hzn] at hz

private theorem and4_bits {A B C D x : Nat}
    (h : (A &&& B &&& C &&& D).testBit x = true) :
    A.testBit x = true ∧ B.testBit x = true ∧ C.testBit x = true ∧ D.testBit x = true := by
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem mem_of_flipStep {K n k Lm T y : Nat} (hkK : k < K) (hK : K < n)
    (hy : (flipStep K n k Lm T).testBit y = true) :
    ∃ x, x < 2 ^ n ∧ T.testBit x = true ∧ ∀ i, y.testBit i =
      if i = k then xor (Lm.testBit x) (x.testBit k || x.testBit K)
      else if i = K then x.testBit k else x.testBit i := by
  have hne : k ≠ K := by omega
  have notLm_val : ∀ {x : Nat}, x < 2 ^ n → (fullSet n ^^^ Lm).testBit x = true → Lm.testBit x = false := by
    intro x hxn h
    rw [Nat.testBit_xor, testBit_fullSet, decide_eq_true hxn] at h
    cases hL : Lm.testBit x <;> simp [hL] at h ⊢
  unfold flipStep at hy
  simp only [Nat.testBit_or, Bool.or_eq_true] at hy
  rcases hy with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · obtain ⟨hT, hLm0, hk0, hK0⟩ := and4_bits h1
    obtain ⟨hyn, hyk⟩ := not_bm_info hk0
    obtain ⟨_, hyK⟩ := not_bm_info hK0
    have hLm := notLm_val hyn hLm0
    refine ⟨y, hyn, hT, fun i => ?_⟩
    by_cases hik : i = k
    · subst hik; simp [hLm, hyk, hyK]
    · by_cases hiK : i = K
      · subst hiK; simp [hik, hyk, hyK]
      · simp [hik, hiK]
  · have h2a := h2; rw [Nat.testBit_shiftLeft] at h2a
    obtain ⟨hle2, h2sh⟩ := Bool.and_eq_true_iff.mp h2a
    have hle2' : 2 ^ k ≤ y := of_decide_eq_true hle2
    have h2b := h2sh; rw [Nat.testBit_shiftRight] at h2b
    obtain ⟨_, _, hk0, hK1⟩ := and4_bits h2b
    obtain ⟨_, hxk⟩ := not_bm_info hk0
    obtain ⟨_, hxK⟩ := bm_info hK1
    have hzk : (y - 2 ^ k).testBit k = false := by
      have hdiv : 2 ^ (k + 1) ∣ 2 ^ K := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdiv
      have hm : (2 ^ K + (y - 2 ^ k)) % 2 ^ (k + 1) = (y - 2 ^ k) % 2 ^ (k + 1) := by
        rw [hc, Nat.add_comm, Nat.add_mul_mod_self_left]
      have hb : (2 ^ K + (y - 2 ^ k)).testBit k = (y - 2 ^ k).testBit k := by
        have t1 := Nat.testBit_mod_two_pow (2 ^ K + (y - 2 ^ k)) (k + 1) k
        have t2 := Nat.testBit_mod_two_pow (y - 2 ^ k) (k + 1) k
        simp only [show k < k + 1 by omega, decide_true, Bool.true_and] at t1 t2
        rw [← t1, ← t2, hm]
      exact hb ▸ hxk
    obtain ⟨hyk, hshr⟩ := of_shl_false h2 hzk
    have hx2 : ((y - 2 ^ k) ^^^ 2 ^ k) ^^^ 2 ^ k = y - 2 ^ k := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hxor_eq : y ^^^ 2 ^ k = y - 2 ^ k := by
      have hy_eq : (y - 2 ^ k) ^^^ 2 ^ k = y := by rw [xor_two_pow_eq_add k _ hzk]; omega
      rwa [hy_eq] at hx2
    obtain ⟨hzK, hA⟩ := of_shr_true hshr (hxor_eq.symm ▸ hxK)
    obtain ⟨hTx, hLm0, hkx, hKx⟩ := and4_bits hA
    obtain ⟨hxlt, hxk'⟩ := not_bm_info hkx
    obtain ⟨_, hxK'⟩ := bm_info hKx
    have hLmx := notLm_val hxlt hLm0
    have hyK : y.testBit K = false := by
      simpa [Nat.testBit_xor, Nat.testBit_two_pow, hne] using hzK
    refine ⟨(y ^^^ 2 ^ k) ^^^ 2 ^ K, hxlt, hTx, fun i => ?_⟩
    by_cases hik : i = k
    · subst hik; simp [hLmx, hxk', hxK', hyk]
    · by_cases hiK : i = K
      · subst hiK; simp [hik, hxk', hyK]
      · have hki : k ≠ i := Ne.symm hik
        have hKi : K ≠ i := Ne.symm hiK
        simp [hik, hiK, hki, hKi, Nat.testBit_xor]
  · have h3b := h3; rw [Nat.testBit_shiftLeft] at h3b
    have hK0 : (y - 2 ^ K).testBit K = false :=
      (not_bm_info (and4_bits (Bool.and_eq_true_iff.mp h3b).2).2.2.2).2
    obtain ⟨hyK, hA⟩ := of_shl_false h3 hK0
    obtain ⟨hTx, hLm0, hkx, hKx⟩ := and4_bits hA
    obtain ⟨hxlt, hxK'⟩ := not_bm_info hKx
    obtain ⟨_, hxk'⟩ := bm_info hkx
    have hLmx := notLm_val hxlt hLm0
    refine ⟨y ^^^ 2 ^ K, hxlt, hTx, fun i => ?_⟩
    by_cases hik : i = k
    · subst hik
      have hyi : y.testBit i = true := by simpa [Nat.testBit_xor, Nat.testBit_two_pow, Ne.symm hne] using hxk'
      simp [hLmx, hxk', hxK', hyi]
    · by_cases hiK : i = K
      · subst hiK; simp [hik, hxk', hyK]
      · have hKi : K ≠ i := Ne.symm hiK
        simp [hik, hiK, hKi, Nat.testBit_xor]
  · obtain ⟨hT, hLm0, hk1, hK1⟩ := and4_bits h4
    obtain ⟨hyn, hyk⟩ := bm_info hk1
    obtain ⟨_, hyK⟩ := bm_info hK1
    have hLm := notLm_val hyn hLm0
    refine ⟨y, hyn, hT, fun i => ?_⟩
    by_cases hik : i = k
    · subst hik; simp [hLm, hyk, hyK]
    · by_cases hiK : i = K
      · subst hiK; simp [hik, hyk, hyK]
      · simp [hik, hiK]
  · have h5b := h5; rw [Nat.testBit_shiftLeft] at h5b
    have hk0 : (y - 2 ^ k).testBit k = false :=
      (not_bm_info (and4_bits (Bool.and_eq_true_iff.mp h5b).2).2.2.1).2
    obtain ⟨hyk, hA⟩ := of_shl_false h5 hk0
    obtain ⟨hTx, hLmx, hkx, hKx⟩ := and4_bits hA
    obtain ⟨hxlt, hxk'⟩ := not_bm_info hkx
    obtain ⟨_, hxK'⟩ := not_bm_info hKx
    refine ⟨y ^^^ 2 ^ k, hxlt, hTx, fun i => ?_⟩
    by_cases hik : i = k
    · subst hik; simp [hLmx, hxk', hxK', hyk]
    · by_cases hiK : i = K
      · subst hiK
        have hyi : y.testBit i = false := by simpa [Nat.testBit_xor, Nat.testBit_two_pow, hne] using hxK'
        simp [hik, hxk', hyi]
      · have hki : k ≠ i := Ne.symm hik
        simp [hik, hiK, hki, Nat.testBit_xor]
  · have h6b := h6; rw [Nat.testBit_shiftRight] at h6b
    have hK1 : (2 ^ K + y).testBit K = true := (bm_info (and4_bits h6b).2.2.2).2
    obtain ⟨hyK, hA⟩ := of_shr_true h6 hK1
    obtain ⟨hTx, hLmx, hkx, hKx⟩ := and4_bits hA
    obtain ⟨hxlt, hxk'⟩ := not_bm_info hkx
    obtain ⟨_, hxK'⟩ := bm_info hKx
    refine ⟨y ^^^ 2 ^ K, hxlt, hTx, fun i => ?_⟩
    by_cases hik : i = k
    · subst hik
      have hyi : y.testBit i = false := by simpa [Nat.testBit_xor, Nat.testBit_two_pow, Ne.symm hne] using hxk'
      simp [hLmx, hxk', hxK', hyi]
    · by_cases hiK : i = K
      · subst hiK; simp [hik, hxk', hyK]
      · have hKi : K ≠ i := Ne.symm hiK
        simp [hik, hiK, hKi, Nat.testBit_xor]
  · have h7a := h7; rw [Nat.testBit_shiftLeft] at h7a
    obtain ⟨hle7, h7sh⟩ := Bool.and_eq_true_iff.mp h7a
    have hle7' : 2 ^ K ≤ y := of_decide_eq_true hle7
    have h7b := h7sh; rw [Nat.testBit_shiftRight] at h7b
    have hxk1 : (2 ^ k + (y - 2 ^ K)).testBit k = true := (bm_info (and4_bits h7b).2.2.1).2
    obtain ⟨_, hA0⟩ := of_shr_true h7sh hxk1
    have hzK : (y - 2 ^ K).testBit K = false := by
      have hxK0 : ((y - 2 ^ K) ^^^ 2 ^ k).testBit K = false := (not_bm_info (and4_bits hA0).2.2.2).2
      simpa [Nat.testBit_xor, Nat.testBit_two_pow, hne] using hxK0
    obtain ⟨hyK, hshl⟩ := of_shl_false h7 hzK
    have hx2 : ((y - 2 ^ K) ^^^ 2 ^ K) ^^^ 2 ^ K = y - 2 ^ K := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hxor_eq : y ^^^ 2 ^ K = y - 2 ^ K := by
      have hy_eq : (y - 2 ^ K) ^^^ 2 ^ K = y := by rw [xor_two_pow_eq_add K _ hzK]; omega
      rwa [hy_eq] at hx2
    obtain ⟨hyk_false, hA⟩ := of_shr_true hshl (hxor_eq.symm ▸ hxk1)
    obtain ⟨hTx, hLmx, hkx, hKx⟩ := and4_bits hA
    obtain ⟨hxlt, hxK'⟩ := not_bm_info hKx
    obtain ⟨_, hxk'⟩ := bm_info hkx
    have hyk : y.testBit k = false := by
      simpa [Nat.testBit_xor, Nat.testBit_two_pow, Ne.symm hne] using hyk_false
    refine ⟨(y ^^^ 2 ^ K) ^^^ 2 ^ k, hxlt, hTx, fun i => ?_⟩
    by_cases hik : i = k
    · subst hik; simp [hLmx, hxk', hxK', hyk]
    · by_cases hiK : i = K
      · subst hiK; simp [hik, hxk', hyK]
      · have hki : k ≠ i := Ne.symm hik
        have hKi : K ≠ i := Ne.symm hiK
        simp [hik, hiK, hki, hKi, Nat.testBit_xor]
  · have h8b := h8; rw [Nat.testBit_shiftRight] at h8b
    have hk1 : (2 ^ k + y).testBit k = true := (bm_info (and4_bits h8b).2.2.1).2
    obtain ⟨hyk, hA⟩ := of_shr_true h8 hk1
    obtain ⟨hTx, hLmx, hkx, hKx⟩ := and4_bits hA
    obtain ⟨hxlt, hxk'⟩ := bm_info hkx
    obtain ⟨_, hxK'⟩ := bm_info hKx
    refine ⟨y ^^^ 2 ^ k, hxlt, hTx, fun i => ?_⟩
    by_cases hik : i = k
    · subst hik; simp [hLmx, hxk', hxK', hyk]
    · by_cases hiK : i = K
      · subst hiK
        have hyi : y.testBit i = true := by simpa [Nat.testBit_xor, Nat.testBit_two_pow, hne] using hxK'
        simp [hik, hxk', hyi]
      · have hki : k ≠ i := Ne.symm hik
        simp [hik, hiK, hki, Nat.testBit_xor]

private theorem sweep_inv (K : Nat) (a : Bool) :
    ∀ k, k ≤ K → ∀ T y, (sweep K a k T).testBit y = true → y < 2 ^ (K + 1) →
      ∃ x, x < 2 ^ (K + 1) ∧ T.testBit x = true ∧
        ∀ i, y.testBit i =
          if i < k then
            rule (if i = 0 then a else x.testBit (i - 1)) (x.testBit i)
              (if i + 1 = k then x.testBit K else x.testBit (i + 1))
          else if i < K then x.testBit i
          else if i = K then (if k = 0 then x.testBit K else x.testBit 0)
          else false
  | 0, _, T, y, hT, hy => ⟨y, hy, hT, fun i => by
      by_cases hiK : i < K
      · simp [hiK]
      · by_cases heq : i = K
        · subst heq; simp [hiK]
        · have hle : K + 1 ≤ i := by omega
          have hlti : y < 2 ^ i := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hle)
          simp [hiK, heq, Nat.testBit_lt_two_pow hlti]⟩
  | k + 1, hk, T, y, hT, hy => by
    unfold sweep at hT
    obtain ⟨x1, hx1lt, hT1, hy_eq⟩ := sweep_inv K a k (by omega) _ y hT hy
    obtain ⟨x, hxlt, hTx, hx1_eq⟩ := mem_of_flipStep (Lm := leftMask (K + 1) a k)
      (by omega : k < K) (by omega : K < K + 1) hT1
    have hLm : (leftMask (K + 1) a k).testBit x = if k = 0 then a else x.testBit (k - 1) := by
      unfold leftMask
      by_cases h0 : k = 0
      · subst h0; cases a <;> simp [testBit_fullSet, hxlt]
      · simp [h0, testBit_bm, hxlt]
    refine ⟨x, hxlt, hTx, fun i => ?_⟩
    rw [hy_eq i]
    by_cases hik : i < k
    · have h1 : x1.testBit i = x.testBit i := by rw [hx1_eq i]; simp [show i ≠ k by omega, show i ≠ K by omega]
      have h2 : (if i = 0 then a else x1.testBit (i - 1)) = (if i = 0 then a else x.testBit (i - 1)) := by
        by_cases hi0 : i = 0
        · simp [hi0]
        · rw [hx1_eq (i - 1)]; simp [hi0, show i - 1 ≠ k by omega, show i - 1 ≠ K by omega]
      have h3 : (if i + 1 = k then x1.testBit K else x1.testBit (i + 1)) = x.testBit (i + 1) := by
        by_cases hik1 : i + 1 = k
        · simp only [hik1, ite_true]; rw [hx1_eq K]; simp [show K ≠ k by omega]
        · simp only [hik1, ite_false]; rw [hx1_eq (i + 1)]
          simp [hik1, show i + 1 ≠ K by omega]
      simp only [hik, show i < k + 1 by omega, ite_true, show ¬ (i + 1 = k + 1) by omega, ite_false]
      rw [h1, h2, h3]
    · by_cases heqk : i = k
      · subst heqk
        simp only [show ¬ i < i by omega, ite_false, show i < K by omega, ite_true, show i < i + 1 by omega]
        rw [hx1_eq i]; simp only [ite_true, hLm]; unfold rule; rfl
      · by_cases hiK : i < K
        · simp only [hik, ite_false, show ¬ i < k + 1 by omega, hiK, ite_true]
          rw [hx1_eq i]; simp [heqk, show i ≠ K by omega]
        · by_cases heqK : i = K
          · subst heqK
            simp only [show ¬ i < k by omega, show ¬ i < k + 1 by omega, show ¬ i < i by omega, ite_false, ite_true, Nat.succ_ne_zero]
            by_cases hk0 : k = 0
            · subst hk0; simp only [ite_true]; rw [hx1_eq i]; simp [show i ≠ 0 by omega]
            · simp only [hk0, ite_false]; rw [hx1_eq 0]; simp [Ne.symm hk0, show (0 : Nat) ≠ i by omega]
          · simp [hik, show ¬ i < k + 1 by omega, hiK, heqK]

theorem fimage_eq_image (K : Nat) (a : Bool) (S : Nat) :
    fimage K a S = image K a S := by
  apply Nat.eq_of_testBit_eq
  intro s
  have hsub : Sub (image K a S) (fimage K a S) := by
    apply imageAux_forall K a S (fun y => (fimage K a S).testBit y = true) _ (2 ^ K) (by omega)
    intro r hr hm z
    exact fimage_mem hr hm z
  cases hf : (fimage K a S).testBit s with
  | false =>
    cases hi : (image K a S).testBit s with
    | false => rfl
    | true => exact absurd (hsub s hi) (by simp [hf])
  | true =>
    symm
    by_cases hK0 : K = 0
    · subst hK0
      have hfull0 : fullSet 0 = 1 := rfl
      unfold fimage sweep at hf
      rw [hfull0] at hf
      have one_bit : ∀ j, (1 : Nat).testBit j = decide (0 = j) := fun j => by
        change (2 ^ 0).testBit j = decide (0 = j)
        exact Nat.testBit_two_pow
      rw [Nat.testBit_and, one_bit] at hf
      obtain ⟨_, hs0d⟩ := Bool.and_eq_true_iff.mp hf
      have hs0 : s = 0 := (of_decide_eq_true hs0d).symm
      subst hs0
      unfold image imageAux
      simp only [Nat.pow_zero]
      by_cases hS0 : S.testBit 0 = true
      · have hst1 : stripStep 0 a false 0 = 0 := Nat.mod_one _
        have hst2 : stripStep 0 a true 0 = 0 := Nat.mod_one _
        have him0 : imageAux 0 a S 0 = 0 := rfl
        rw [him0, ite_eq_left hS0, hst1, hst2]
        decide
      · have hS0f : S.testBit 0 = false := Bool.eq_false_iff.mpr hS0
        have hmask : S &&& 1 = 0 := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, one_bit]
          by_cases hj : 0 = j
          · subst hj; simp [hS0f]
          · simp [hj]
        simp [hmask] at hf
    · unfold fimage at hf
      simp only [Nat.testBit_and, testBit_fullSet, Nat.testBit_or, Nat.testBit_shiftRight,
        Bool.and_eq_true, Bool.or_eq_true] at hf
      obtain ⟨hy_or, hslt⟩ := hf
      have hslt' : s < 2 ^ K := of_decide_eq_true hslt
      obtain ⟨y, hTy, hylt, hybits⟩ : ∃ y,
          (sweep K a K ((S &&& fullSet K) ||| ((S &&& fullSet K) <<< 2 ^ K))).testBit y = true ∧
          y < 2 ^ (K + 1) ∧ ∀ i < K, y.testBit i = s.testBit i := by
        rcases hy_or with hy1 | hy2
        · refine ⟨s, hy1, Nat.lt_trans hslt' (Nat.pow_lt_pow_right (by omega) (by omega)), fun i _ => rfl⟩
        · refine ⟨2 ^ K + s, hy2, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
          have hdiv : 2 ^ (i + 1) ∣ 2 ^ K := Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨c, hc⟩ := hdiv
          have t1 := Nat.testBit_mod_two_pow (2 ^ K + s) (i + 1) i
          have t2 := Nat.testBit_mod_two_pow s (i + 1) i
          simp only [show i < i + 1 by omega, decide_true, Bool.true_and] at t1 t2
          rw [← t1, ← t2, hc, Nat.add_comm, Nat.add_mul_mod_self_left]
      obtain ⟨x, hxlt, hx0, hspec⟩ := sweep_inv K a K (Nat.le_refl K) _ y hTy hylt
      let r := x % 2 ^ K
      let z := x.testBit K
      have hrlt : r < 2 ^ K := Nat.mod_lt x (Nat.two_pow_pos K)
      have hrbit : ∀ i < K, r.testBit i = x.testBit i := fun i hi => by
        simp [r, Nat.testBit_mod_two_pow, hi]
      have hSr : S.testBit r = true := by
        rw [Nat.testBit_or] at hx0
        rcases Bool.or_eq_true_iff.mp hx0 with hL | hR
        · rw [Nat.testBit_and] at hL
          obtain ⟨hSx, hfx⟩ := Bool.and_eq_true_iff.mp hL
          have hxl2K : x < 2 ^ K := of_decide_eq_true (by rwa [testBit_fullSet] at hfx)
          have hxeq : x = r := (Nat.mod_eq_of_lt hxl2K).symm
          exact hxeq ▸ hSx
        · rw [Nat.testBit_shiftLeft] at hR
          obtain ⟨hge, hsubx⟩ := Bool.and_eq_true_iff.mp hR
          have hge' : 2 ^ K ≤ x := of_decide_eq_true hge
          have hsub_eq : x - 2 ^ K = r := by
            have : x < 2 * 2 ^ K := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hxlt
            have hm : (2 ^ K + (x - 2 ^ K)) % 2 ^ K = (x - 2 ^ K) % 2 ^ K := by
              rw [Nat.add_comm]; exact Nat.add_mod_right (x - 2 ^ K) (2 ^ K)
            have hlt_sub : x - 2 ^ K < 2 ^ K := by omega
            have he1 : 2 ^ K + (x - 2 ^ K) = x := by omega
            rw [he1, Nat.mod_eq_of_lt hlt_sub] at hm
            exact hm.symm
          rw [hsub_eq, Nat.testBit_and] at hsubx
          exact (Bool.and_eq_true_iff.mp hsubx).1
      have hs_eq : s = stripStep K a z r := by
        apply Nat.eq_of_testBit_eq; intro i
        by_cases hiK : i < K
        · rw [← hybits i hiK, hspec i, testBit_stripStep K a z r hrlt i hiK]
          simp only [hiK, ite_true]
          have h1 : (if i = 0 then a else x.testBit (i - 1)) = (if i = 0 then a else r.testBit (i - 1)) := by
            by_cases hi0 : i = 0
            · simp only [hi0, ite_true]
            · simp only [hi0, ite_false, hrbit (i - 1) (by omega)]
          have h2 : x.testBit i = r.testBit i := (hrbit i hiK).symm
          have h3 : (if i + 1 = K then x.testBit K else x.testBit (i + 1)) =
              (if i + 1 = K then z else r.testBit (i + 1)) := by
            by_cases hi1 : i + 1 = K
            · simp only [hi1, ite_true, z]
            · simp only [hi1, ite_false, hrbit (i + 1) (by omega)]
          rw [h1, h2, h3]
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hslt' (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (stripStep_lt K a z r) (Nat.pow_le_pow_right (by omega) (by omega)))]
      rw [hs_eq]
      exact mem_imageAux hSr z (2 ^ K) hrlt


theorem fword_eq_applyWord (K : Nat) : ∀ (u : List Bool) (S : Nat),
    u.foldl (fun acc a => fimage K a acc) S = applyWord K u S
  | [], _ => rfl
  | a :: u, S => by
    rw [List.foldl_cons, applyWord, fimage_eq_image K a S]
    exact fword_eq_applyWord K u (image K a S)

private theorem bool_or_peel (x y a b : Bool) : ((x || a) || (y || b)) = ((x || y) || (a || b)) := by
  cases x <;> cases y <;> cases a <;> cases b <;> rfl

theorem and_or_distrib_r (A B M : Nat) : (A ||| B) &&& M = (A &&& M) ||| (B &&& M) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases A.testBit i <;> cases B.testBit i <;> cases M.testBit i <;> rfl

private theorem shl_or_distrib (A B s : Nat) : (A ||| B) <<< s = (A <<< s) ||| (B <<< s) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  cases decide (i ≥ s) <;> simp

private theorem shr_or_distrib (A B s : Nat) : (A ||| B) >>> s = (A >>> s) ||| (B >>> s) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftRight]

private theorem flipStep_or (K n k Lm T1 T2 : Nat) :
    flipStep K n k Lm (T1 ||| T2) = flipStep K n k Lm T1 ||| flipStep K n k Lm T2 := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold flipStep
  simp only [and_or_distrib_r, shl_or_distrib, shr_or_distrib, Nat.testBit_or]
  conv => rhs; rw [bool_or_peel]
  conv => rhs; arg 1; rw [bool_or_peel]
  conv => rhs; arg 1; arg 1; rw [bool_or_peel]
  conv => rhs; arg 1; arg 1; arg 1; rw [bool_or_peel]
  conv => rhs; arg 1; arg 1; arg 1; arg 1; rw [bool_or_peel]
  conv => rhs; arg 1; arg 1; arg 1; arg 1; arg 1; rw [bool_or_peel]
  conv => rhs; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; rw [bool_or_peel]

private theorem sweep_or (K : Nat) (a : Bool) : ∀ (k T1 T2 : Nat),
    sweep K a k (T1 ||| T2) = sweep K a k T1 ||| sweep K a k T2
  | 0, _, _ => rfl
  | k + 1, T1, T2 => by
    simp only [sweep, flipStep_or]
    exact sweep_or K a k _ _

theorem image_or (K : Nat) (a : Bool) (X Y : Nat) :
    image K a (X ||| Y) = image K a X ||| image K a Y := by
  rw [← fimage_eq_image, ← fimage_eq_image, ← fimage_eq_image]
  unfold fimage; dsimp only []
  simp only [and_or_distrib_r, shl_or_distrib, sweep_or, shr_or_distrib]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or]
  conv => rhs; rw [bool_or_peel]
  conv => rhs; arg 1; rw [bool_or_peel]
  conv => rhs; arg 2; rw [bool_or_peel]

theorem applyWord_or (K : Nat) : ∀ (u : List Bool) (X Y : Nat),
    applyWord K u (X ||| Y) = applyWord K u X ||| applyWord K u Y
  | [], _, _ => rfl
  | a :: u, X, Y => by
    simp only [applyWord, image_or]
    exact applyWord_or K u _ _

end Ruliology.CellularAutomata.Rule30FastImage
