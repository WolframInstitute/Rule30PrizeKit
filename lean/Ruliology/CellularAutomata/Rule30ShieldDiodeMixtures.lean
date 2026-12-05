module

public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Sub-9 black-shield and `col+1 = 1` white-diode infinite mixture grammars

This module proves unconditional exclusion theorems for three infinite multi-parameter
periodic block grammars at every column of every Rule 30 configuration with a leftmost
black cell (and hence for the single-seed center column `Rule30Prize.center`):

1. **Sub-9 black-shield two-parameter mixture grammar (`K = 8`, `warm = 1`).**
   Every nonempty periodic mixture of blocks from
   `Sub9Block`: `1^q 0^m 10` (`q ≥ 8, m ≥ 3`), `1^q 010`, `1^q 001010`, and `1^q 0110010`
   (`q ≥ 8`) is unconditionally excluded (`not_eventually_sub9_mixture_leftFinite`,
   `not_eventually_sub9_run10_leftFinite`, `not_eventually_sub9_mixture_center`). Every
   block captures all `256` width-`8` strips into the `242`-strip entry basin `S8` in one
   block and maps `S8` through the `54`-strip black shield `A9_8` with unique OR-mask,
   strictly below the `r ≥ 9` black-run barrier (`Rule30BlackRuns`, `Rule30GrammarRuns`)
   and the `r ≥ 16` bound (`Rule30BlackRunsLe8`).

2. **Variable-gap `q ≥ 6` mixture for `0^q 101111011` (`K = 9`, `warm = 4`).**
   Every nonempty variable-gap mixture of `0^q 101111011` with independent `q ≥ 6` (and in
   particular every repeating word `0^q 101111011` for all `q ≥ 6`, with maximum black run
   `4`) is unconditionally excluded (`not_eventually_white6_101111011_mixture_leftFinite`,
   `not_eventually_white6_101111011_leftFinite`, `not_eventually_white6_101111011_center`),
   lowering the white-padding bound for `101111011` from `Rule30ArbitraryWhitePadding.paddingThreshold 9` to `6`
   (also wired into `Rule30PaddedWords.paddedBound` alongside `1000011` and `1111011` at `q ≥ 8`).

3. **Unified `col+1 = 1` white-diode multi-parameter mixture grammars (`K = 9`, `|Aw8| = 69`).**
   Under `d = 0`, `col+1 = 1` is permanently invariant for all `0^q` (`q ≥ 1`) with all-`1`
   OR-mask, and `0^8` collapses `{col+1 = 1}` into the `69`-strip attractor `Aw8`.
   - Every nonempty periodic mixture of the `13` capturing multi-block families (all `q ≥ 8`,
     no `≥ 17` gap needed): seven fixed tails (`11`, `10011`, `110011`, `1000011`, `1011011`,
     `1111011`, `101111011`), three two-parameter parity families (`0^q 1 0^(2k) 11` for
     `k ≥ 1`, `0^q 11 0^(2k) 11` for `k ≥ 1`, `0^q 1111 0^(2k+1) 11` for `k ≥ 0`),
     `0^q 10 1^r 011` (`r ∈ {2, 3, 4} ∨ 6 ≤ r`), and `0^q 1^r 0` (`r ≥ 9`) captures all
     `512` strips into `{col+1 = 1}` within `6` blocks and is unconditionally excluded
     (`not_eventually_diode_capturing_mixture_leftFinite`, `not_eventually_mid10Run_leftFinite`,
     `not_eventually_even1_diode_leftFinite`, `not_eventually_even11_diode_leftFinite`,
     `not_eventually_odd1111_diode_leftFinite`).
   - Every nonempty periodic mixture of all `20` preserving families (adding `1111`, `11101`,
     `101011`, `1001111`, `1010101`, `1101011`, and `0^q 10 1^r 011` for `r = 1, 5`) containing
     at least one `1`-block reset (`0^q 1^r 0` with `q ≥ 8, r ≥ 9` or `0^q 10 1^r 011` with
     `q ≥ 8, r ≥ 8`) is unconditionally excluded (`not_eventually_diode_reset_mixture_leftFinite`,
     `not_eventually_1010101_with_reset_leftFinite`).
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30ShieldDiodeMixtures

open Rule30Jen Rule30Prize Rule30Realization Rule30StripCertificates
open Rule30FastImage Rule30FiniteStrips Rule30FiniteMaskedJen

/-! ## Section 1: Bit-parallel basin & block-forcing engine -/

/-- `O(1)` bitwise subset check: every bit set in `A` is also set in `B`. -/
def fsub (A B : Nat) : Bool := (A &&& B) == A

theorem fsub_self (A : Nat) : fsub A A = true := by
  unfold fsub; rw [Nat.and_self]; simp

theorem fsub_spec {A B : Nat} (h : fsub A B = true) {r : Nat} (hr : A.testBit r = true) :
    B.testBit r = true := by
  have heq : A &&& B = A := beq_iff_eq.mp h
  have hbit := congrArg (fun n : Nat => n.testBit r) heq
  rw [Nat.testBit_and, hr, Bool.true_and] at hbit
  exact hbit

/-- Apply bit-parallel `fimage` along a word `u`. -/
def fimageW (K : Nat) : List Bool → Nat → Nat
  | [], S => S
  | a :: u, S => fimageW K u (fimage K a S)

theorem fimageW_append (K : Nat) : ∀ (u v : List Bool) (S : Nat),
    fimageW K (u ++ v) S = fimageW K v (fimageW K u S)
  | [], _, _ => rfl
  | a :: u, v, S => fimageW_append K u v (fimage K a S)

/-- `O(1)` test that every `r < 2 ^ K` in `S` has bit `0` equal to `false`. -/
def fcol0 (K S : Nat) : Bool := (S &&& fullSet K &&& bm 0 K) == 0

/-- `O(1)` test that every `r < 2 ^ K` in `S` has bit `0` equal to `true`. -/
def fcol1 (K S : Nat) : Bool := (S &&& (fullSet K ^^^ bm 0 K)) == 0

theorem fcol0_spec {K S r : Nat} (h : fcol0 K S = true) (hr : r < 2 ^ K)
    (hS : S.testBit r = true) : r.testBit 0 = false := by
  have heq : S &&& fullSet K &&& bm 0 K = 0 := beq_iff_eq.mp h
  have hbit := congrArg (fun n : Nat => n.testBit r) heq
  rw [Nat.testBit_and, Nat.testBit_and, hS, testBit_fullSet, testBit_bm] at hbit
  cases hb : r.testBit 0
  · rfl
  · simp [hr, hb] at hbit

theorem fcol1_spec {K S r : Nat} (h : fcol1 K S = true) (hr : r < 2 ^ K)
    (hS : S.testBit r = true) : r.testBit 0 = true := by
  have heq : S &&& (fullSet K ^^^ bm 0 K) = 0 := beq_iff_eq.mp h
  have hbit := congrArg (fun n : Nat => n.testBit r) heq
  rw [Nat.testBit_and, Nat.testBit_xor, hS, testBit_fullSet, testBit_bm] at hbit
  cases hb : r.testBit 0
  · simp [hr, hb] at hbit
  · rfl

/-- Check that every white tick of `u` starting from strip set `S` forces a constant `col+1`. -/
def funiqueW (K : Nat) : List Bool → Nat → Bool
  | [], _ => true
  | a :: u, S => (a || fcol0 K S || fcol1 K S) && funiqueW K u (fimage K a S)

/-- Deterministic OR-mask emitted at offset `s` along `u` from strip set `S`. -/
def fmaskW (K : Nat) : List Bool → Nat → Nat → Bool
  | [], _, _ => false
  | a :: _, S, 0 => a || !fcol0 K S
  | a :: u, S, s + 1 => fmaskW K u (fimage K a S) s

/-- Column `i` of `x` reads word `u` starting at time `t`. -/
def Reads (x : Int → Bool) (i : Int) (t : Nat) (u : List Bool) : Prop :=
  ∀ s, s < u.length → evol x (t + s) i = u.getD s false

theorem reads_append {x : Int → Bool} {i : Int} {t : Nat} {u v : List Bool}
    (h : Reads x i t (u ++ v)) :
    Reads x i t u ∧ Reads x i (t + u.length) v := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have h1 := h s (by simp; omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hs] at h1
    simpa [List.getD_eq_getElem?_getD] using h1
  · have h1 := h (u.length + s) (by simp; omega)
    rw [← Nat.add_assoc] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right u.length s),
      show u.length + s - u.length = s by omega] at h1
    simpa [List.getD_eq_getElem?_getD] using h1

theorem replicate_add {α : Type} (a : α) : ∀ m n,
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a
  | 0, n => by simp
  | m + 1, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega, List.replicate_succ, List.replicate_succ,
      replicate_add a m n, List.cons_append]

theorem len_replicate_flatten {α : Type} (w : List α) : ∀ n,
    (List.replicate n w).flatten.length = n * w.length
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.length_append, len_replicate_flatten w n,
      Nat.succ_mul, Nat.add_comm]

theorem reads_cons {x : Int → Bool} {i : Int} {t : Nat} {a : Bool} {u : List Bool}
    (h : Reads x i t (a :: u)) :
    evol x t i = a ∧ Reads x i (t + 1) u := by
  refine ⟨by simpa using h 0 (by simp), fun s hs => ?_⟩
  have h1 := h (s + 1) (by simp; omega)
  rw [show t + (s + 1) = t + 1 + s by omega] at h1
  simpa using h1

/-- Soundness of `fimageW`: the actual width-`K` strip remains inside `fimageW K u S`. -/
theorem enc_fimageW {x : Int → Bool} {K : Nat} {i : Int} :
    ∀ (u : List Bool) (t r S : Nat), Enc x K t i r → S.testBit r = true →
      Reads x i t u →
      ∃ r', Enc x K (t + u.length) i r' ∧ (fimageW K u S).testBit r' = true
  | [], t, r, S, he, hS, _ => ⟨r, he, hS⟩
  | a :: u, t, r, S, he, hS, hru => by
    obtain ⟨ha, htail⟩ := reads_cons hru
    have he1 := enc_step he
    rw [ha] at he1
    have hS1 := fimage_mem (a := a) he.1 hS (evol x t (i + 1 + K))
    obtain ⟨r', he', hS'⟩ := enc_fimageW u (t + 1) _ _ he1 hS1 htail
    refine ⟨r', ?_, hS'⟩
    rw [show t + (a :: u).length = t + 1 + u.length by simp; omega]
    exact he'

/-- Determinism of `orCol` along `u` when `funiqueW K u S = true`. -/
theorem orCol_funiqueW {x : Int → Bool} {K : Nat} {i : Int} (hK : 1 ≤ K) :
    ∀ (u : List Bool) (t r S : Nat), Enc x K t i r → S.testBit r = true →
      Reads x i t u → funiqueW K u S = true →
      ∀ s, s < u.length → orCol x i (t + s) = fmaskW K u S s
  | [], _, _, _, _, _, _, _, s, hs => by simp at hs
  | a :: u, t, r, S, he, hS, hru, huniq, s, hs => by
    obtain ⟨ha, htail⟩ := reads_cons hru
    unfold funiqueW at huniq
    rw [Bool.and_eq_true] at huniq
    obtain ⟨hhead, hrest⟩ := huniq
    cases s with
    | zero =>
      simp only [Nat.add_zero, fmaskW, orCol, ha]
      cases a
      · simp only [Bool.false_or] at hhead ⊢
        have hcell : evol x t (i + 1) = r.testBit 0 := by
          simpa using (he.2 0 (by omega)).symm
        rw [hcell]
        cases hc0 : fcol0 K S
        · rw [hc0, Bool.false_or] at hhead
          rw [fcol1_spec hhead he.1 hS]; rfl
        · rw [fcol0_spec hc0 he.1 hS]; rfl
      · rfl
    | succ s =>
      have he1 := enc_step he
      rw [ha] at he1
      have hS1 := fimage_mem (a := a) he.1 hS (evol x t (i + 1 + K))
      rw [show t + (s + 1) = (t + 1) + s by omega]
      exact orCol_funiqueW hK u (t + 1) _ _ he1 hS1 htail hrest s (by simp at hs; omega)

/-- `BlockMaps K A B w`: reading `w` maps every strip in `A` into `B`. -/
def BlockMaps (K A B : Nat) (w : List Bool) : Prop :=
  ∀ (x : Int → Bool) (i : Int) (t r : Nat),
    Enc x K t i r → A.testBit r = true → Reads x i t w →
    ∃ r', Enc x K (t + w.length) i r' ∧ B.testBit r' = true

/-- `BlockDet K A B w`: reading `w` maps `A` into `B` AND determines a state-independent OR-mask. -/
def BlockDet (K A B : Nat) (w : List Bool) : Prop :=
  ∃ m : Nat → Bool,
    ∀ (x : Int → Bool) (i : Int) (t r : Nat),
      Enc x K t i r → A.testBit r = true → Reads x i t w →
      (∃ r', Enc x K (t + w.length) i r' ∧ B.testBit r' = true) ∧
      (∀ s, s < w.length → orCol x i (t + s) = m s)

theorem blockMaps_weaken {K A A' B B' : Nat} {w : List Bool}
    (hA : fsub A' A = true) (hB : fsub B B' = true) (h : BlockMaps K A B w) :
    BlockMaps K A' B' w := by
  intro x i t r he hr hru
  obtain ⟨r', he', hr'⟩ := h x i t r he (fsub_spec hA hr) hru
  exact ⟨r', he', fsub_spec hB hr'⟩

theorem blockMaps_of_fsub {K A B : Nat} {w : List Bool}
    (h : fsub (fimageW K w A) B = true) : BlockMaps K A B w := by
  intro x i t r he hr hru
  obtain ⟨r', he', hr'⟩ := enc_fimageW w t r A he hr hru
  exact ⟨r', he', fsub_spec h hr'⟩

theorem blockMaps_append {K A B C : Nat} {u v : List Bool}
    (hu : BlockMaps K A B u) (hv : BlockMaps K B C v) : BlockMaps K A C (u ++ v) := by
  intro x i t r he hr hruv
  obtain ⟨hru, hrv⟩ := reads_append hruv
  obtain ⟨r1, he1, hr1⟩ := hu x i t r he hr hru
  obtain ⟨r2, he2, hr2⟩ := hv x i (t + u.length) r1 he1 hr1 hrv
  rw [List.length_append, ← Nat.add_assoc]
  exact ⟨r2, he2, hr2⟩

theorem blockMaps_replicate_ge {K A P : Nat} {a : Bool} {q0 q : Nat}
    (hq : q0 ≤ q)
    (h0 : fsub (fimageW K (List.replicate q0 a) A) P = true)
    (hloop : fsub (fimage K a P) P = true) :
    BlockMaps K A P (List.replicate q a) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = q0 + d := ⟨q - q0, by omega⟩
  rw [replicate_add]
  refine blockMaps_append (blockMaps_of_fsub h0) ?_
  clear hq
  induction d with
  | zero =>
    intro x i t r he hr _
    exact ⟨r, by simpa using he, hr⟩
  | succ d ih =>
    rw [show d + 1 = 1 + d by omega, replicate_add]
    exact blockMaps_append (blockMaps_of_fsub (w := [a]) hloop) ih

theorem blockMaps_replicate_even {K A P : Nat} {a : Bool} {b0 k : Nat}
    (h0 : fsub (fimageW K (List.replicate b0 a) A) P = true)
    (hloop : fsub (fimage K a (fimage K a P)) P = true) :
    BlockMaps K A P (List.replicate (b0 + 2 * k) a) := by
  rw [replicate_add]
  refine blockMaps_append (blockMaps_of_fsub h0) ?_
  induction k with
  | zero =>
    intro x i t r he hr _
    exact ⟨r, by simpa using he, hr⟩
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, replicate_add]
    exact blockMaps_append (blockMaps_of_fsub (w := [a, a]) hloop) ih

theorem blockDet_of_funiqueW {K A B : Nat} {w : List Bool} (hK : 1 ≤ K)
    (hsub : fsub (fimageW K w A) B = true) (huniq : funiqueW K w A = true) :
    BlockDet K A B w := by
  refine ⟨fmaskW K w A, fun x i t r he hr hru => ⟨?_, ?_⟩⟩
  · exact blockMaps_of_fsub hsub x i t r he hr hru
  · exact orCol_funiqueW hK w t r A he hr hru huniq

theorem blockDet_append {K A B C : Nat} {u v : List Bool}
    (hu : BlockDet K A B u) (hv : BlockDet K B C v) : BlockDet K A C (u ++ v) := by
  obtain ⟨mu, hmu⟩ := hu
  obtain ⟨mv, hmv⟩ := hv
  refine ⟨fun s => if s < u.length then mu s else mv (s - u.length), fun x i t r he hr hruv => ?_⟩
  obtain ⟨hru, hrv⟩ := reads_append hruv
  obtain ⟨⟨r1, he1, hr1⟩, hdu⟩ := hmu x i t r he hr hru
  obtain ⟨⟨r2, he2, hr2⟩, hdv⟩ := hmv x i (t + u.length) r1 he1 hr1 hrv
  refine ⟨?_, fun s hs => ?_⟩
  · rw [List.length_append, ← Nat.add_assoc]
    exact ⟨r2, he2, hr2⟩
  · by_cases hlt : s < u.length
    · simp only [hlt, ite_true]
      exact hdu s hlt
    · simp only [hlt, ite_false]
      rw [List.length_append] at hs
      have h1 := hdv (s - u.length) (by omega)
      rw [show t + u.length + (s - u.length) = t + s by omega] at h1
      exact h1

theorem blockDet_replicate_true_ge {K A P : Nat} {q0 q : Nat}
    (hq : q0 ≤ q)
    (h0 : fsub (fimageW K (List.replicate q0 true) A) P = true)
    (hloop : fsub (fimage K true P) P = true) :
    BlockDet K A P (List.replicate q true) := by
  refine ⟨fun _ => true, fun x i t r he hr hru => ⟨blockMaps_replicate_ge hq h0 hloop x i t r he hr hru, fun s hs => ?_⟩⟩
  have h1 := hru s hs
  rw [List.length_replicate] at hs
  have hget : (List.replicate q true).getD s false = true := by
    simp [List.getD_eq_getElem?_getD, hs]
  rw [hget] at h1
  simp [orCol, h1]

theorem blockDet_replicate_false_ge {K A P : Nat} {q0 q : Nat} (hK : 1 ≤ K)
    (hq : q0 ≤ q)
    (h0 : fsub (fimageW K (List.replicate q0 false) A) P = true)
    (huniq0 : funiqueW K (List.replicate q0 false) A = true)
    (hloop : fsub (fimage K false P) P = true)
    (hcolP : fcol1 K P = true) :
    BlockDet K A P (List.replicate q false) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = q0 + d := ⟨q - q0, by omega⟩
  rw [replicate_add]
  refine blockDet_append (blockDet_of_funiqueW hK h0 huniq0) ?_
  refine ⟨fun _ => true, fun x i t r he hr hru => ?_⟩
  have hmap : BlockMaps K P P (List.replicate d false) := by
    clear hq hru he hr
    induction d with
    | zero => intro x' i' t' r' he' hr' _; exact ⟨r', by simpa using he', hr'⟩
    | succ d' ih =>
      rw [show d' + 1 = 1 + d' by omega, replicate_add]
      exact blockMaps_append (blockMaps_of_fsub (w := [false]) hloop) ih
  refine ⟨hmap x i t r he hr hru, fun s hs => ?_⟩
  rw [List.length_replicate] at hs
  have hpref : Reads x i t (List.replicate s false) := fun j hj => by
    rw [List.length_replicate] at hj
    have h1 := hru j (by rw [List.length_replicate]; omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, show j < d by omega, hj,
      ite_true, Option.getD_some] at h1 ⊢
    exact h1
  have hmapS : BlockMaps K P P (List.replicate s false) := by
    clear hs hru hpref hmap
    induction s with
    | zero => intro x' i' t' r' he' hr' _; exact ⟨r', by simpa using he', hr'⟩
    | succ s' ih =>
      rw [show s' + 1 = 1 + s' by omega, replicate_add]
      exact blockMaps_append (blockMaps_of_fsub (w := [false]) hloop) ih
  obtain ⟨r', he', hr'⟩ := hmapS x i t r he hr hpref
  rw [List.length_replicate] at he'
  have hbit := fcol1_spec hcolP he'.1 hr'
  have hcell : evol x (t + s) (i + 1) = r'.testBit 0 := by
    simpa using (he'.2 0 (by omega)).symm
  unfold orCol
  rw [hcell, hbit, Bool.or_true]

theorem blockDet_replicate_false_even {K A P : Nat} {b0 k : Nat} (hK : 1 ≤ K)
    (h0 : fsub (fimageW K (List.replicate b0 false) A) P = true)
    (huniq0 : funiqueW K (List.replicate b0 false) A = true)
    (hloop : fsub (fimage K false (fimage K false P)) P = true)
    (huniq2 : funiqueW K [false, false] P = true) :
    BlockDet K A P (List.replicate (b0 + 2 * k) false) := by
  rw [replicate_add]
  refine blockDet_append (blockDet_of_funiqueW hK h0 huniq0) ?_
  induction k with
  | zero =>
    refine ⟨fun _ => false, fun _ _ _ r he hr _ => ⟨⟨r, by simpa using he, hr⟩, fun s hs => by simp at hs⟩⟩
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, replicate_add]
    exact blockDet_append (blockDet_of_funiqueW hK (w := [false, false]) hloop huniq2) ih

theorem blockDet_flatten {K B : Nat} :
    ∀ (ws : List (List Bool)), (∀ w ∈ ws, BlockDet K B B w) → BlockDet K B B ws.flatten
  | [], _ => ⟨fun _ => false, fun _ _ _ r he hr _ => ⟨⟨r, by simpa using he, hr⟩, fun s hs => by simp at hs⟩⟩
  | w :: ws, h => by
    rw [List.flatten_cons]
    exact blockDet_append (h w (by simp)) (blockDet_flatten ws (fun w' hw' => h w' (by simp [hw'])))

/-- Helper: `EventuallyWord` implies `Reads` on every full period block. -/
theorem reads_period_of_eventuallyWord {x : Int → Bool} {i : Int} {T : Nat} {w : List Bool}
    (hT : ∀ t, T ≤ t → evol x t i = w.getD ((t - T) % w.length) false) (m : Nat) :
    Reads x i (T + m * w.length) w := by
  intro s hs
  rw [hT _ (by omega), show T + m * w.length + s - T = s + m * w.length by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

/-- **Main Master Exclusion Theorem:** If `w` (nonempty) captures `fullSet K` into `B` in `k`
periods (`BlockMaps K (fullSet K) B (List.replicate k w).flatten`) and `BlockDet K B B w`,
then `w` is excluded at every column of every configuration with a leftmost black cell. -/
theorem not_eventuallyWord_of_capture_and_det {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    {K k : Nat} {B : Nat} {w : List Bool} (hw : 0 < w.length)
    (hcap : BlockMaps K (fullSet K) B (List.replicate k w).flatten)
    (hdet : BlockDet K B B w) : ¬ EventuallyWord x i w := by
  intro hword
  obtain ⟨T, hT⟩ := hword
  have hcper : EventuallyPeriodic (fun t => evol x t i) := by
    refine ⟨T, w.length, hw, fun t ht => ?_⟩
    change evol x (t + w.length) i = evol x t i
    rw [hT t ht, hT (t + w.length) (by omega),
      show t + w.length - T = (t - T) + w.length by omega, Nat.add_mod_right]
  -- After k periods from T, the strip enters B.
  have hreads_k : ∀ n, Reads x i T (List.replicate n w).flatten := by
    intro n
    induction n with
    | zero => intro s hs; simp at hs
    | succ n ih =>
      rw [show n + 1 = n + 1 from rfl, replicate_add, List.flatten_append]
      have hlen : (List.replicate n w).flatten.length = n * w.length := len_replicate_flatten w n
      intro s hs
      rw [List.length_append] at hs
      by_cases hlt : s < (List.replicate n w).flatten.length
      · have h1 := ih s hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        simpa [List.getD_eq_getElem?_getD] using h1
      · have h2 : s - n * w.length < w.length := by
          simp only [List.replicate_one, List.flatten_singleton] at hs
          omega
        have h3 := reads_period_of_eventuallyWord hT n (s - n * w.length) h2
        rw [show T + n * w.length + (s - n * w.length) = T + s by omega] at h3
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
        simp only [List.replicate_one, List.flatten_singleton]
        simpa [List.getD_eq_getElem?_getD] using h3
  have h0 := enc_encRow (x := x) K T i
  have hfull : (fullSet K).testBit (encRow x T i K) = true := by
    unfold fullSet; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h0.1
  obtain ⟨r0, he0, hr0⟩ := hcap x i T _ h0 hfull (hreads_k k)
  rw [len_replicate_flatten w k] at he0
  obtain ⟨m, hm⟩ := hdet
  have hinv : ∀ p, ∃ r, Enc x K (T + (k + p) * w.length) i r ∧ B.testBit r = true := by
    intro p
    induction p with
    | zero => exact ⟨r0, by simpa using he0, hr0⟩
    | succ p ih =>
      obtain ⟨r, he, hr⟩ := ih
      obtain ⟨⟨r', he', hr'⟩, _⟩ := hm x i (T + (k + p) * w.length) r he hr (reads_period_of_eventuallyWord hT (k + p))
      refine ⟨r', ?_, hr'⟩
      rw [show T + (k + (p + 1)) * w.length = T + (k + p) * w.length + w.length by
        rw [show k + (p + 1) = (k + p) + 1 by omega, Nat.succ_mul]; omega]
      exact he'
  have hor : EventuallyPeriodic (orCol x i) := by
    refine ⟨T + k * w.length, w.length, hw, fun t ht => ?_⟩
    have hq : k ≤ (t - T) / w.length := (Nat.le_div_iff_mul_le hw).2 (by omega)
    let p := (t - T) / w.length - k
    let s := (t - T) % w.length
    have hs : s < w.length := Nat.mod_lt _ hw
    have ht_eq : t = T + (k + p) * w.length + s := by
      have hd := Nat.div_add_mod (t - T) w.length
      have hp : k + p = (t - T) / w.length := by omega
      rw [hp, Nat.mul_comm]; omega
    have ht_next : t + w.length = T + (k + (p + 1)) * w.length + s := by
      rw [show k + (p + 1) = (k + p) + 1 by omega, Nat.succ_mul]; omega
    obtain ⟨r1, he1, hr1⟩ := hinv p
    obtain ⟨_, hd1⟩ := hm x i _ r1 he1 hr1 (reads_period_of_eventuallyWord hT (k + p))
    obtain ⟨r2, he2, hr2⟩ := hinv (p + 1)
    obtain ⟨_, hd2⟩ := hm x i _ r2 he2 hr2 (reads_period_of_eventuallyWord hT (k + (p + 1)))
    rw [ht_next, hd2 s hs, ht_eq, hd1 s hs]
  exact orCol_not_eventuallyPeriodic hlo hzero i hcper hor

/-- Specialization to the single-seed center column `Rule30Prize.center`. -/
theorem not_eventuallyWord_center_of_leftFinite {w : List Bool}
    (h : ∀ (x : Int → Bool) (lo : Int), x lo = true → (∀ p, p < lo → x p = false) →
      ∀ i : Int, ¬ EventuallyWord x i w) :
    ¬ Rule30StripCertificates.EventuallyWord w := by
  intro ⟨T, hT⟩
  have hlo : seed 0 = true := rfl
  have hzero : ∀ p : Int, p < 0 → seed p = false := by
    intro p hp; simp [seed, show p ≠ 0 by omega]
  refine h seed 0 hlo hzero 0 ⟨T, fun t ht => ?_⟩
  rw [evol_seed]
  exact hT t ht

/-! ## Section 2: Pillar 1 — Sub-9 black-shield two-parameter mixture grammar (`K = 8`) -/

/-- The `54`-strip universal `1^9` black shield at `K = 8`. -/
def A9_8 : Nat := 0x4444444444044444444444044404444404440444400444044444440444044444
/-- The `1^8` image of `fullSet 8`. -/
def B8_8 : Nat := 0x4646444646044446464644044604444604460446420444044644440446044446
/-- The `242`-strip entry basin mapped into `A9_8` in `8` black ticks. -/
def S8_8 : Nat := 0xfff7ffdffff7ffdffff7ffdffff7fffffff7ffdffff7ffdffff7ffdffff7ffff
/-- The `0^3`-pumped white attractor from `A9_8`. -/
def Z3_8 : Nat := 0xa82aa22aa822a22828288222a822a22aa02aa02a2820822228288222a822a22a
/-- The `0^3`-pumped white attractor from `B8_8`. -/
def Z3_B8 : Nat := 0xa82aa22aa822a22828288222a822a22aa02aa02a2820822228288222a822a22a

theorem cert_K8_A9_loop : fsub (fimage 8 true A9_8) A9_8 = true := by decide +kernel
theorem cert_K8_B8_init : fsub (fimageW 8 (List.replicate 8 true) (fullSet 8)) B8_8 = true := by decide +kernel
theorem cert_K8_B8_loop : fsub (fimage 8 true B8_8) B8_8 = true := by decide +kernel
theorem cert_K8_S8_to_A9 : fsub (fimageW 8 (List.replicate 8 true) S8_8) A9_8 = true := by decide +kernel
theorem cert_K8_Z3_init : fsub (fimageW 8 [false, false, false] A9_8) Z3_8 = true := by decide +kernel
theorem cert_K8_Z3_uniq : funiqueW 8 [false, false, false] A9_8 = true := by decide +kernel
theorem cert_K8_Z3_loop : fsub (fimage 8 false Z3_8) Z3_8 = true := by decide +kernel
theorem cert_K8_Z3_col1 : fcol1 8 Z3_8 = true := by decide +kernel
theorem cert_K8_Z3_10_sub : fsub (fimageW 8 [true, false] Z3_8) S8_8 = true := by decide +kernel
theorem cert_K8_Z3_10_uniq : funiqueW 8 [true, false] Z3_8 = true := by decide +kernel
theorem cert_K8_Z3B_init : fsub (fimageW 8 [false, false, false] B8_8) Z3_B8 = true := by decide +kernel
theorem cert_K8_Z3B_loop : fsub (fimage 8 false Z3_B8) Z3_B8 = true := by decide +kernel
theorem cert_K8_Z3B_10_sub : fsub (fimageW 8 [true, false] Z3_B8) S8_8 = true := by decide +kernel
theorem cert_K8_010_cap : fsub (fimageW 8 [false, true, false] B8_8) S8_8 = true := by decide +kernel
theorem cert_K8_010_sub : fsub (fimageW 8 [false, true, false] A9_8) S8_8 = true := by decide +kernel
theorem cert_K8_010_uniq : funiqueW 8 [false, true, false] A9_8 = true := by decide +kernel
theorem cert_K8_001010_cap : fsub (fimageW 8 [false, false, true, false, true, false] B8_8) S8_8 = true := by decide +kernel
theorem cert_K8_001010_sub : fsub (fimageW 8 [false, false, true, false, true, false] A9_8) S8_8 = true := by decide +kernel
theorem cert_K8_001010_uniq : funiqueW 8 [false, false, true, false, true, false] A9_8 = true := by decide +kernel
theorem cert_K8_0110010_cap : fsub (fimageW 8 [false, true, true, false, false, true, false] B8_8) S8_8 = true := by decide +kernel
theorem cert_K8_0110010_sub : fsub (fimageW 8 [false, true, true, false, false, true, false] A9_8) S8_8 = true := by decide +kernel
theorem cert_K8_0110010_uniq : funiqueW 8 [false, true, true, false, false, true, false] A9_8 = true := by decide +kernel
theorem cert_K8_S8_in_full : fsub S8_8 (fullSet 8) = true := by decide +kernel

/-- Block grammar for the sub-9 (`q ≥ 8`) black-shield infinite mixture theorem. -/
inductive Sub9Block where
  | run10 (q m : Nat)
  | tail010 (q : Nat)
  | tail001010 (q : Nat)
  | tail0110010 (q : Nat)

def Sub9Block.valid : Sub9Block → Prop
  | .run10 q m => 8 ≤ q ∧ 3 ≤ m
  | .tail010 q => 8 ≤ q
  | .tail001010 q => 8 ≤ q
  | .tail0110010 q => 8 ≤ q

def Sub9Block.word : Sub9Block → List Bool
  | .run10 q m => List.replicate q true ++ List.replicate m false ++ [true, false]
  | .tail010 q => List.replicate q true ++ [false, true, false]
  | .tail001010 q => List.replicate q true ++ [false, false, true, false, true, false]
  | .tail0110010 q => List.replicate q true ++ [false, true, true, false, false, true, false]

theorem Sub9Block.word_pos (b : Sub9Block) : 0 < b.word.length := by
  cases b <;> simp [Sub9Block.word] <;> omega

theorem Sub9Block.captures {b : Sub9Block} (hb : b.valid) :
    BlockMaps 8 (fullSet 8) S8_8 b.word := by
  cases b with
  | run10 q m =>
    obtain ⟨hq, hm⟩ := hb
    rw [Sub9Block.word, List.append_assoc]
    exact blockMaps_append (blockMaps_replicate_ge hq cert_K8_B8_init cert_K8_B8_loop)
      (blockMaps_append (blockMaps_replicate_ge hm cert_K8_Z3B_init cert_K8_Z3B_loop)
        (blockMaps_of_fsub cert_K8_Z3B_10_sub))
  | tail010 q =>
    exact blockMaps_append (blockMaps_replicate_ge hb cert_K8_B8_init cert_K8_B8_loop)
      (blockMaps_of_fsub cert_K8_010_cap)
  | tail001010 q =>
    exact blockMaps_append (blockMaps_replicate_ge hb cert_K8_B8_init cert_K8_B8_loop)
      (blockMaps_of_fsub cert_K8_001010_cap)
  | tail0110010 q =>
    exact blockMaps_append (blockMaps_replicate_ge hb cert_K8_B8_init cert_K8_B8_loop)
      (blockMaps_of_fsub cert_K8_0110010_cap)

theorem Sub9Block.det {b : Sub9Block} (hb : b.valid) :
    BlockDet 8 S8_8 S8_8 b.word := by
  cases b with
  | run10 q m =>
    obtain ⟨hq, hm⟩ := hb
    rw [Sub9Block.word, List.append_assoc]
    exact blockDet_append (blockDet_replicate_true_ge hq cert_K8_S8_to_A9 cert_K8_A9_loop)
      (blockDet_append
        (blockDet_replicate_false_ge (by omega) hm cert_K8_Z3_init cert_K8_Z3_uniq
          cert_K8_Z3_loop cert_K8_Z3_col1)
        (blockDet_of_funiqueW (by omega) cert_K8_Z3_10_sub cert_K8_Z3_10_uniq))
  | tail010 q =>
    exact blockDet_append (blockDet_replicate_true_ge hb cert_K8_S8_to_A9 cert_K8_A9_loop)
      (blockDet_of_funiqueW (by omega) cert_K8_010_sub cert_K8_010_uniq)
  | tail001010 q =>
    exact blockDet_append (blockDet_replicate_true_ge hb cert_K8_S8_to_A9 cert_K8_A9_loop)
      (blockDet_of_funiqueW (by omega) cert_K8_001010_sub cert_K8_001010_uniq)
  | tail0110010 q =>
    exact blockDet_append (blockDet_replicate_true_ge hb cert_K8_S8_to_A9 cert_K8_A9_loop)
      (blockDet_of_funiqueW (by omega) cert_K8_0110010_sub cert_K8_0110010_uniq)

theorem sub9_list_captures :
    ∀ (bs : List Sub9Block), bs ≠ [] → (∀ b ∈ bs, b.valid) →
      BlockMaps 8 (fullSet 8) S8_8 (bs.map Sub9Block.word).flatten
  | [], hne, _ => absurd rfl hne
  | [b], _, hv => by
    simpa using b.captures (hv b (by simp))
  | b :: b' :: bs, _, hv => by
    rw [List.map_cons, List.flatten_cons]
    refine blockMaps_append (b.captures (hv b (by simp))) ?_
    have hdet := blockDet_flatten ((b' :: bs).map Sub9Block.word) (fun w hw => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      exact c.det (hv c (by simp [hc])))
    obtain ⟨_, hm⟩ := hdet
    intro x i t r he hr hru
    exact (hm x i t r he hr hru).1

/-- **Headline 1 (Sub-9 black-shield infinite mixture grammar, all left-finite seeds):**
Every nonempty periodic mixture of `1^q 0^m 10` (`q ≥ 8, m ≥ 3`), `1^q 010`, `1^q 001010`,
and `1^q 0110010` (`q ≥ 8`) is excluded at every column of every configuration with a
leftmost black cell. -/
theorem not_eventually_sub9_mixture_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (bs : List Sub9Block) (hne : bs ≠ []) (hv : ∀ b ∈ bs, b.valid) :
    ¬ EventuallyWord x i (bs.map Sub9Block.word).flatten := by
  have hpos : 0 < (bs.map Sub9Block.word).flatten.length := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons b rest =>
      simp only [List.map_cons, List.flatten_cons, List.length_append]
      have := b.word_pos; omega
  have hcap : BlockMaps 8 (fullSet 8) S8_8 (List.replicate 1 (bs.map Sub9Block.word).flatten).flatten := by
    rw [List.replicate_one, List.flatten_singleton]
    exact sub9_list_captures bs hne hv
  have hdet : BlockDet 8 S8_8 S8_8 (bs.map Sub9Block.word).flatten :=
    blockDet_flatten _ (fun w hw => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      exact c.det (hv c hc))
  exact not_eventuallyWord_of_capture_and_det hlo hzero i hpos hcap hdet

/-- **Headline 2 (Two-parameter `1^q 0^m 10` exclusion, all `q ≥ 8, m ≥ 3`):** -/
theorem not_eventually_sub9_run10_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (q m : Nat) (hq : 8 ≤ q) (hm : 3 ≤ m) :
    ¬ EventuallyWord x i (List.replicate q true ++ List.replicate m false ++ [true, false]) := by
  have h := not_eventually_sub9_mixture_leftFinite hlo hzero i [.run10 q m] (by simp)
    (fun b hb => by simp at hb; subst hb; exact ⟨hq, hm⟩)
  simpa [Sub9Block.word] using h

/-- **Headline 3 (Single-seed center corollary for the sub-9 mixture grammar):** -/
theorem not_eventually_sub9_mixture_center (bs : List Sub9Block) (hne : bs ≠ [])
    (hv : ∀ b ∈ bs, b.valid) :
    ¬ Rule30StripCertificates.EventuallyWord (bs.map Sub9Block.word).flatten :=
  not_eventuallyWord_center_of_leftFinite fun _ _ hlo hzero i =>
    not_eventually_sub9_mixture_leftFinite hlo hzero i bs hne hv

/-! ## Section 3: Pillar 2A — Variable-gap `q ≥ 6` white-padding exclusion `0^q 101111011` (`K = 9`) -/

def tail101111011 : List Bool := [true, false, true, true, true, true, false, true, true]

def W6_S0 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def W6_S1 : Nat := 0x62c224c0628024c0c2c224006280a0c220c2a04242802480c2c224806280a4c2628024c0628084c0804220004280248020c2a04242802480c2c224806280a4c2
def W6_S2 : Nat := 0x2002240022802480804224006280a0422002a04202802480804224006280a0c220002400220084c080422000428020802002a04202802080804224006280a0c2
def W6_S3 : Nat := 0x2002200022802480800224002280a0022002a04202802480804224002280a082200020002200848080022000028020802002a04202802080804224002280a082
def W6_S4 : Nat := 0x2000200020800080800020002000a0002000a00000802080800020002000a080200020002000808080002000000020802000a00000802080800020002000a080
def W6_A0 : Nat := 0xa86ab22aa122222820290222a12a222ba82aa02b2820022220298262a828222ba862322a802222292009802221280222a828a0232820122220288262a828222b
def W6_A1 : Nat := 0xa028a02aa020222820280222a020202aa028a02a2020022220288222a020222a8020202a802022282008802220200022a028a0222020002220288222a020222a
def W6_A2 : Nat := 0x2028a02a2020222820280222a020202aa028a02a2020022020280222a020222a0020202a002022282008802220200022a028a0222020002020280222a0202228
def W6_A3 : Nat := 0x2028202a2020202820280022202020282028202a2020002020280022202020280020202800202028200800222020002020282022202000202028002220202028
def W6_A4 : Nat := 0x20282028202020282028002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028

theorem cert_W6_S0_eq : W6_S0 = fullSet 9 := by decide +kernel
theorem cert_W6_0a : fsub (fimageW 9 (List.replicate 6 false) W6_S0) W6_A0 = true := by decide +kernel
theorem cert_W6_0b : fsub (fimage 9 false W6_A0) W6_A0 = true := by decide +kernel
theorem cert_W6_0c : fsub (fimageW 9 tail101111011 W6_A0) W6_S1 = true := by decide +kernel
theorem cert_W6_1a : fsub (fimageW 9 (List.replicate 6 false) W6_S1) W6_A1 = true := by decide +kernel
theorem cert_W6_1b : fsub (fimage 9 false W6_A1) W6_A1 = true := by decide +kernel
theorem cert_W6_1c : fsub (fimageW 9 tail101111011 W6_A1) W6_S2 = true := by decide +kernel
theorem cert_W6_2a : fsub (fimageW 9 (List.replicate 6 false) W6_S2) W6_A2 = true := by decide +kernel
theorem cert_W6_2b : fsub (fimage 9 false W6_A2) W6_A2 = true := by decide +kernel
theorem cert_W6_2c : fsub (fimageW 9 tail101111011 W6_A2) W6_S3 = true := by decide +kernel
theorem cert_W6_3a : fsub (fimageW 9 (List.replicate 6 false) W6_S3) W6_A3 = true := by decide +kernel
theorem cert_W6_3b : fsub (fimage 9 false W6_A3) W6_A3 = true := by decide +kernel
theorem cert_W6_3c : fsub (fimageW 9 tail101111011 W6_A3) W6_S4 = true := by decide +kernel
theorem cert_W6_4a : fsub (fimageW 9 (List.replicate 6 false) W6_S4) W6_A4 = true := by decide +kernel
theorem cert_W6_4u : funiqueW 9 (List.replicate 6 false) W6_S4 = true := by decide +kernel
theorem cert_W6_4b : fsub (fimage 9 false W6_A4) W6_A4 = true := by decide +kernel
theorem cert_W6_4c1 : fcol1 9 W6_A4 = true := by decide +kernel
theorem cert_W6_4t : fsub (fimageW 9 tail101111011 W6_A4) W6_S4 = true := by decide +kernel
theorem cert_W6_4tu : funiqueW 9 tail101111011 W6_A4 = true := by decide +kernel
theorem cert_W6_mono1 : fsub W6_S1 W6_S0 = true := by decide +kernel
theorem cert_W6_mono2 : fsub W6_S2 W6_S1 = true := by decide +kernel
theorem cert_W6_mono3 : fsub W6_S3 W6_S2 = true := by decide +kernel
theorem cert_W6_mono4 : fsub W6_S4 W6_S3 = true := by decide +kernel

def W6_S : Nat → Nat
  | 0 => W6_S0
  | 1 => W6_S1
  | 2 => W6_S2
  | 3 => W6_S3
  | _ => W6_S4

def white6Word (q : Nat) : List Bool := List.replicate q false ++ tail101111011

theorem white6_step (k : Nat) {q : Nat} (hq : 6 ≤ q) :
    BlockMaps 9 (W6_S k) (W6_S (k + 1)) (white6Word q) := by
  cases k with
  | zero => exact blockMaps_append (blockMaps_replicate_ge hq cert_W6_0a cert_W6_0b) (blockMaps_of_fsub cert_W6_0c)
  | succ k => cases k with
    | zero => exact blockMaps_append (blockMaps_replicate_ge hq cert_W6_1a cert_W6_1b) (blockMaps_of_fsub cert_W6_1c)
    | succ k => cases k with
      | zero => exact blockMaps_append (blockMaps_replicate_ge hq cert_W6_2a cert_W6_2b) (blockMaps_of_fsub cert_W6_2c)
      | succ k => cases k with
        | zero => exact blockMaps_append (blockMaps_replicate_ge hq cert_W6_3a cert_W6_3b) (blockMaps_of_fsub cert_W6_3c)
        | succ _ => exact blockMaps_append (blockMaps_replicate_ge hq cert_W6_4a cert_W6_4b) (blockMaps_of_fsub cert_W6_4t)

theorem white6_mono (k : Nat) : fsub (W6_S (k + 1)) (W6_S k) = true := by
  cases k with
  | zero => exact cert_W6_mono1
  | succ k => cases k with
    | zero => exact cert_W6_mono2
    | succ k => cases k with
      | zero => exact cert_W6_mono3
      | succ k => cases k with
        | zero => exact cert_W6_mono4
        | succ _ => exact fsub_self W6_S4

theorem white6_det {q : Nat} (hq : 6 ≤ q) : BlockDet 9 W6_S4 W6_S4 (white6Word q) :=
  blockDet_append
    (blockDet_replicate_false_ge (by omega) hq cert_W6_4a cert_W6_4u cert_W6_4b cert_W6_4c1)
    (blockDet_of_funiqueW (by omega) cert_W6_4t cert_W6_4tu)

theorem white6_stage_advance (k : Nat) :
    ∀ (qs : List Nat), qs ≠ [] → (∀ q ∈ qs, 6 ≤ q) →
      BlockMaps 9 (W6_S k) (W6_S (k + 1)) (qs.map white6Word).flatten
  | [], hne, _ => absurd rfl hne
  | [q], _, hq => by simpa using white6_step k (hq q (by simp))
  | q :: q' :: qs, _, hq => by
    rw [List.map_cons, List.flatten_cons]
    have h1 := white6_step k (hq q (by simp))
    have h2 : BlockMaps 9 (W6_S (k + 1)) (W6_S (k + 1)) ((q' :: qs).map white6Word).flatten :=
      blockMaps_weaken (fsub_self _) (white6_mono (k + 1))
        (white6_stage_advance (k + 1) (q' :: qs) (by simp) (fun r hr => hq r (by simp [hr])))
    exact blockMaps_append h1 h2

/-- **Headline 4 (Sub-7 white-padding variable-gap mixture, all `q_i ≥ 6`):**
Every nonempty periodic mixture `0^(q_1) 101111011 ... 0^(q_k) 101111011` with independent
`q_i ≥ 6` is excluded at every column of every configuration with a leftmost black cell. -/
theorem not_eventually_white6_101111011_mixture_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (qs : List Nat) (hne : qs ≠ []) (hq : ∀ q ∈ qs, 6 ≤ q) :
    ¬ EventuallyWord x i (qs.map white6Word).flatten := by
  let W := (qs.map white6Word).flatten
  have hpos : 0 < W.length := by
    cases qs with
    | nil => exact absurd rfl hne
    | cons q rest =>
      simp [W, white6Word, tail101111011]
      omega
  have hcap : BlockMaps 9 (fullSet 9) W6_S4 (List.replicate 4 W).flatten := by
    rw [← cert_W6_S0_eq, show (4 : Nat) = 1 + (1 + (1 + 1)) by rfl,
      replicate_add, List.flatten_append, replicate_add, List.flatten_append,
      replicate_add, List.flatten_append]
    simp only [List.replicate_one, List.flatten_singleton]
    exact blockMaps_append (white6_stage_advance 0 qs hne hq)
      (blockMaps_append (white6_stage_advance 1 qs hne hq)
        (blockMaps_append (white6_stage_advance 2 qs hne hq)
          (white6_stage_advance 3 qs hne hq)))
  have hdet : BlockDet 9 W6_S4 W6_S4 W :=
    blockDet_flatten _ (fun w hw => by
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hw
      exact white6_det (hq q hqm))
  exact not_eventuallyWord_of_capture_and_det hlo hzero i hpos hcap hdet

/-- **Headline 5 (Single padded word `0^q 101111011`, all `q ≥ 6`):**
Lowers the white-padding bound for `101111011` from `Rule30ArbitraryWhitePadding.paddingThreshold 9` to `6` (max black run `4`). -/
theorem not_eventually_white6_101111011_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (q : Nat) (hq : 6 ≤ q) :
    ¬ EventuallyWord x i (List.replicate q false ++ tail101111011) := by
  have h := not_eventually_white6_101111011_mixture_leftFinite hlo hzero i [q] (by simp)
    (fun r hr => by simp at hr; subst hr; exact hq)
  simpa [white6Word] using h

/-- **Headline 6 (Single-seed center corollary for `0^q 101111011`, all `q ≥ 6`):** -/
theorem not_eventually_white6_101111011_center (q : Nat) (hq : 6 ≤ q) :
    ¬ Rule30StripCertificates.EventuallyWord (List.replicate q false ++ tail101111011) :=
  not_eventuallyWord_center_of_leftFinite fun _ _ hlo hzero i =>
    not_eventually_white6_101111011_leftFinite hlo hzero i q hq

/-! ## Section 4: Pillar 2B — Unified `col+1 = 1` white-diode multi-parameter grammar (`K = 9`) -/

/-- The `256`-strip permanent white-diode half-space `{r < 512 | col+1(r) = 1}`. -/
def col1_9 : Nat := bm 0 9
/-- The `69`-strip attractor reached from `col1_9` after `0^8`. -/
def Aw8_9 : Nat := 0x20282028202020282028002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028
/-- The `103`-strip `1^9` black shield at `K = 9`. -/
def A9_9 : Nat := 0x44444444440444444444440444040444044404444004440444444404440444444404444444044444044404044404440404440444400444044444440444044444
/-- Pumped `1^r` (`r ≥ 3`) attractor from `Aw8_9` after `10`. -/
def P_mid10_r3 : Nat := 0x44400444440404444400040404040440044004404004040444400404040404444400044444000444044004000004040404400440400404044440040404040444
/-- Pumped `1^r` (`r ≥ 8`) attractor from `fullSet 9` after `0^8 10` (1-block reset!). -/
def P_mid10_r8_full : Nat := 0x44464446460444464444440446040446044604464204440444444404460444464404444644044446044404044604440404460446420444044444440446044446
/-- Pumped `0^(2k)` attractors from `Aw8_9` after `1`, `11`, and `1111`. -/
def B_even1 : Nat := 0xa828a82880282828282880288028a828a828a80808288028282880288828a8288828a828802828282808802800288028a828a800082880282828802888282828
def B_even11 : Nat := 0xa82880288820a028282880208820a0288028a00808208020282880208820a028882000288820202820088020082080208028a00808208020082880208820a028
def B_odd1111 : Nat := 0xa02880288020a02828288020882020288028a02808208020282880208820a028882080288020a02820088020082080208028a02808208020082880208820a028

/-- The 6-stage joint capture chain `E0 ⊇ E1 ⊇ ... ⊇ E6 ⊆ col1_9` for all 13 capturing families. -/
def E_cap : Nat → Nat
  | 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1 => 0xebdeeddeee9cedcacbc76c8cee9dadc6a9dea9dec6896c8ccbc76c9cea9dacceea9dedceea9ccdce89c6289cc6892c8ca9dea8dec6896c8ccbc36c9cea9dacce
  | 2 => 0xebdeecdeee8caccacac62c8cee8cacc6a9dea8dec2882c8ccac66c9cea89acceea9cecceaa8c8cca88c6289cc6882c8ca9dea8dec2886c8ccac26c9cea89acce
  | 3 => 0xaaceacceea8cacca8ac22c8cea8ca8c6a8cea8cec2882c8c8ac22c8cea88acceaa8cacceaa8c8cca88c2288cc288288ca8cea8cec2882c8c8ac22c8cea88acce
  | 4 => 0xaa8aacceea8cacca8ac22c8cea88a886a88aa8cec2882c8c8ac22c88ea88a88eaa88accaaa8c8cca88c2288cc288288ca88ea8cec288288c8ac22c8cea88a88a
  | 5 => 0xaa8aa88aea88a88a8ac22888ea88a882a88aa88ac28828888ac22888ea88a88aaa88a88aaa88888a88c22888c2882888a88aa88ac28828888ac22888ea88a88a
  | _ => 0xaa8aa88aaa88a88a8a822888aa88a882a88aa88a828828888a822888aa88a88aaa88a88aaa88888a8882288882882888a88aa88a828828888a822888aa88a88a

def EA_cap : Nat → Nat
  | 0 => 0x2868b02aa120222820290222a120222ba828a02b2020022220290262a028222b0060302a802022292009802221200222a828a0232020102220280262a028222b
  | 1 => 0x2028a02a2020222820280222a020202aa028a02a2020022220280222a020222a0020202a002022282008802220200022a028a0222020002220280222a020222a
  | 2 => 0x2028202a20202028202800222020202a2028202a20200022202800222020202a0020202a0020202820080022202000222028202220200022202800222020202a
  | 3 => 0x2028202a20202028202800222020202a2028202a20200020202800222020202a0020202a00202028200800222020002220282022202000202028002220202028
  | 4 => 0x2028202a2020202820280022202020282028202a2020002020280022202020280020202800202028200800222020002020282022202000202028002220202028
  | _ => 0x20282028202020282028002020202028202820282020002020280020202020280020202800202028200800202020002020282020202000202028002020202028

def EB1_cap : Nat → Nat
  | 0 => 0xa86aba6aa32a3a2a2a29826aa328aa2aa86aaa6b292a926a2a29826aab28aa2aa86aba6a822a3a2b2a29806a2128822aa86aaa63292a926a2829826aab28aa2a
  | 1 => 0xa868ba6aa12a2a2a2a29802aa128aa2aa868aa6b292a822a2a29806aa928aa2aa868ba2a802a2a2b2a29806a2128822aa86aaa63292a922a2828806aa9282a2a
  | 2 => 0xa828aa2aa02a2a2a2a28802aa028aa2aa828aa2a282a822a2a28802aa828aa2a8828aa2a802a2a2a2a28802a2028802aa82aaa22282a822a2828802aa8282a2a
  | 3 => 0xa828aa2aa02a2a2a2a28802aa028a82aa828aa2a2828822a2a28802aa828a82a8828aa2a802a2a2a2a28802a2028802aa82aaa222828802a2828802aa8282828
  | 4 => 0xa828a82aa028282a2828802aa028a828a828a8082828802a2828802aa828a8288828a82a8028282a2828802820288028a828a8002828802a2828802aa8282828
  | _ => 0xa828a82880282828282880288028a828a828a80808288028282880288828a8288828a828802828282808802800288028a828a800082880282828802888282828

def EB11_cap : Nat → Nat
  | 0 => 0xaa2aa22aa862b2282a288222aa6aa22aa22aa22a282a92222a288222aa6aa22a8a22222aaa62222822288222282a922aa22aa22a282a92222a288222aa6aa22a
  | 1 => 0xa82aa22aa822a22828288222aa22a22aa22aa22a2822822228288222aa22a22a8822222aaa2222282028822228228222a228a22a2822822228288222aa22a22a
  | 2 => 0xa82aa02aa822a22828288222aa22a22aa22aa02a2820822228288222aa20a22a8822202aaa2222282028822228208222a228a02a2820802228288222aa20a228
  | 3 => 0xa828a0288820a22828288222a820a22aa028a0280820802228288220a820a02888202028882020282028822228208222a028a02808208022282880228820a028
  | 4 => 0xa82880288820a028282880208820a0288028a02808208020282880208820a028882000288820202820288020082080208028a02808208020082880208820a028
  | _ => 0xa82880288820a028282880208820a0288028a00808208020282880208820a028882000288820202820088020082080208028a00808208020082880208820a028

def EB1111_cap : Nat → Nat
  | 0 => 0xa868b8a8a928a82ba869882aa928aa2ba868a829a968882aa8e9886aa828aa2ba868b8aaa828a0292829882029288a22a868a829a968982aa8e8886aa828aa2b
  | 1 => 0xa828a8288828a028a828882088282828a828a82888288828a82888208828a8288820a8288820a0282808882008288820a828a82888288828a82888208828a028
  | 2 => 0xa028a8288828a0282828882088282828a028a02808288828282888208828a8288820a8288820a0282808882008288820a828a02808288828282888208828a028
  | 3 => 0xa02888288828a02828288820882820288028a02808288020282880208828a028882080288820a02828088820082880208828a02808288020082880208828a028
  | 4 => 0xa02880288028a02828288020882820288028a02808288020282880208828a028882080288020a02828088020082880208028a02808288020082880208828a028
  | _ => 0xa02880288020a02828288020882020288028a02808208020282880208820a028882080288020a02820088020082080208028a02808208020082880208820a028

def EP6_cap : Nat → Nat
  | 0 => 0xc647c4464605c447c6454404468484478447844642054405c6454405468544474605c4464605c44684440404468544058447044642054405c645440546854447
  | 1 => 0x44464446440444464444440446040446044604464204440444444404460404464404444644004446044404044604040404460446420404044444440446040446
  | 2 => 0x44424446440444464444440446040446044604464204440444444404460404464400444644004446044404044604040404460446420404044444440406040446
  | 3 => 0x44000446440444464440440444040440040404464204440444444400460004444400044644004446044004044004040404040444420404044444440006000444
  | 4 => 0x44000440440404444400040004000440040004404004040444400400040004444400044044000444040004000000040404000440400404044440040004000444
  | _ => 0x44000440440004444400040004000440040004404000040444000400040004444400044044000444040004000000040404000440400004044400040004000444

/-- The 13 fixed multi-block tails preserving `col1_9` from `Aw8_9` (`q ≥ 8`). -/
inductive DiodeTail where
  | t11 | t10011 | t110011 | t1000011 | t1011011 | t1111011 | t101111011
  | t1111 | t11101 | t101011 | t1001111 | t1010101 | t1101011
  deriving DecidableEq

def DiodeTail.bits : DiodeTail → List Bool
  | .t11        => [true, true]
  | .t10011     => [true, false, false, true, true]
  | .t110011    => [true, true, false, false, true, true]
  | .t1000011   => [true, false, false, false, false, true, true]
  | .t1011011   => [true, false, true, true, false, true, true]
  | .t1111011   => [true, true, true, true, false, true, true]
  | .t101111011 => [true, false, true, true, true, true, false, true, true]
  | .t1111      => [true, true, true, true]
  | .t11101     => [true, true, true, false, true]
  | .t101011    => [true, false, true, false, true, true]
  | .t1001111   => [true, false, false, true, true, true, true]
  | .t1010101   => [true, false, true, false, true, false, true]
  | .t1101011   => [true, true, false, true, false, true, true]

def DiodeTail.capturing : DiodeTail → Bool
  | .t11 | .t10011 | .t110011 | .t1000011 | .t1011011 | .t1111011 | .t101111011 => true
  | _ => false

def allDiodeTails : List DiodeTail :=
  [.t11, .t10011, .t110011, .t1000011, .t1011011, .t1111011, .t101111011,
   .t1111, .t11101, .t101011, .t1001111, .t1010101, .t1101011]

def capDiodeTails : List DiodeTail :=
  [.t11, .t10011, .t110011, .t1000011, .t1011011, .t1111011, .t101111011]

/-- Unified multi-parameter white-diode block family (`q ≥ 8`, zero `≥ 17` gap required). -/
inductive DiodeBlock where
  | fixed (q : Nat) (t : DiodeTail)
  | mid10Run (q r : Nat)
  | even1 (q k : Nat)
  | even11 (q k : Nat)
  | odd1111 (q k : Nat)
  | bridge9 (q r : Nat)

def DiodeBlock.valid : DiodeBlock → Prop
  | .fixed q _ => 8 ≤ q
  | .mid10Run q r => 8 ≤ q ∧ 1 ≤ r
  | .even1 q k => 8 ≤ q ∧ 1 ≤ k
  | .even11 q k => 8 ≤ q ∧ 1 ≤ k
  | .odd1111 q _ => 8 ≤ q
  | .bridge9 q r => 8 ≤ q ∧ 9 ≤ r

/-- Capturing subfamily (all 13 families jointly capture `fullSet 9` into `col1_9` in `6` blocks). -/
def DiodeBlock.capturing : DiodeBlock → Prop
  | .fixed _ t => t.capturing = true
  | .mid10Run _ r => r = 2 ∨ r = 3 ∨ r = 4 ∨ 6 ≤ r
  | .even1 _ _ => True
  | .even11 _ _ => True
  | .odd1111 _ _ => True
  | .bridge9 _ _ => True

/-- `1`-block universal reset subfamily (maps `fullSet 9` directly into `col1_9` in `1` block). -/
def DiodeBlock.resets : DiodeBlock → Prop
  | .bridge9 _ _ => True
  | .mid10Run _ r => 8 ≤ r
  | _ => False

def DiodeBlock.word : DiodeBlock → List Bool
  | .fixed q t => List.replicate q false ++ t.bits
  | .mid10Run q r => List.replicate q false ++ [true, false] ++ List.replicate r true ++ [false, true, true]
  | .even1 q k => List.replicate q false ++ [true] ++ List.replicate (2 * k) false ++ [true, true]
  | .even11 q k => List.replicate q false ++ [true, true] ++ List.replicate (2 * k) false ++ [true, true]
  | .odd1111 q k => List.replicate q false ++ [true, true, true, true] ++ List.replicate (2 * k + 1) false ++ [true, true]
  | .bridge9 q r => List.replicate q false ++ List.replicate r true ++ [false]

theorem DiodeBlock.word_pos (b : DiodeBlock) : 0 < b.word.length := by
  cases b with
  | fixed q t => cases t <;> simp [DiodeBlock.word, DiodeTail.bits]
  | mid10Run q r => simp [DiodeBlock.word]; omega
  | even1 q k => simp [DiodeBlock.word]; omega
  | even11 q k => simp [DiodeBlock.word]; omega
  | odd1111 q k => simp [DiodeBlock.word]; omega
  | bridge9 q r => simp [DiodeBlock.word]; omega

-- Core K=9 white-diode certificates (all `decide +kernel`, < 0.2s total!)
theorem cert_D9_0_init : fsub (fimageW 9 (List.replicate 8 false) col1_9) Aw8_9 = true := by decide +kernel
theorem cert_D9_0_uniq : funiqueW 9 (List.replicate 8 false) col1_9 = true := by decide +kernel
theorem cert_D9_0_loop : fsub (fimage 9 false Aw8_9) Aw8_9 = true := by decide +kernel
theorem cert_D9_0_col1 : fcol1 9 Aw8_9 = true := by decide +kernel
theorem cert_D9_allFixed :
    allDiodeTails.all (fun t => fsub (fimageW 9 t.bits Aw8_9) col1_9 && funiqueW 9 t.bits Aw8_9) = true := by
  decide +kernel
theorem cert_D9_mid10_r1 :
    (fsub (fimageW 9 [true, false, true, false, true, true] Aw8_9) col1_9 &&
     funiqueW 9 [true, false, true, false, true, true] Aw8_9) = true := by decide +kernel
theorem cert_D9_mid10_r2 :
    (fsub (fimageW 9 [true, false, true, true, false, true, true] Aw8_9) col1_9 &&
     funiqueW 9 [true, false, true, true, false, true, true] Aw8_9) = true := by decide +kernel
theorem cert_D9_mid10_pre : funiqueW 9 [true, false] Aw8_9 = true := by decide +kernel
theorem cert_D9_mid10_r3_init :
    fsub (fimageW 9 (List.replicate 3 true) (fimageW 9 [true, false] Aw8_9)) P_mid10_r3 = true := by decide +kernel
theorem cert_D9_mid10_r3_loop : fsub (fimage 9 true P_mid10_r3) P_mid10_r3 = true := by decide +kernel
theorem cert_D9_mid10_r3_end :
    (fsub (fimageW 9 [false, true, true] P_mid10_r3) col1_9 &&
     funiqueW 9 [false, true, true] P_mid10_r3) = true := by decide +kernel
theorem cert_D9_even1_init :
    (fsub (fimageW 9 [false, false] (fimageW 9 [true] Aw8_9)) B_even1 &&
     funiqueW 9 [false, false] (fimageW 9 [true] Aw8_9)) = true := by decide +kernel
theorem cert_D9_even1_loop :
    (fsub (fimage 9 false (fimage 9 false B_even1)) B_even1 &&
     funiqueW 9 [false, false] B_even1) = true := by decide +kernel
theorem cert_D9_even1_end :
    (fsub (fimageW 9 [true, true] B_even1) col1_9 && funiqueW 9 [true, true] B_even1) = true := by decide +kernel
theorem cert_D9_even11_init :
    (fsub (fimageW 9 [false, false] (fimageW 9 [true, true] Aw8_9)) B_even11 &&
     funiqueW 9 [false, false] (fimageW 9 [true, true] Aw8_9)) = true := by decide +kernel
theorem cert_D9_even11_loop :
    (fsub (fimage 9 false (fimage 9 false B_even11)) B_even11 &&
     funiqueW 9 [false, false] B_even11) = true := by decide +kernel
theorem cert_D9_even11_end :
    (fsub (fimageW 9 [true, true] B_even11) col1_9 && funiqueW 9 [true, true] B_even11) = true := by decide +kernel
theorem cert_D9_odd1111_init :
    (fsub (fimageW 9 [false] (fimageW 9 [true, true, true, true] Aw8_9)) B_odd1111 &&
     funiqueW 9 [false] (fimageW 9 [true, true, true, true] Aw8_9)) = true := by decide +kernel
theorem cert_D9_odd1111_loop :
    (fsub (fimage 9 false (fimage 9 false B_odd1111)) B_odd1111 &&
     funiqueW 9 [false, false] B_odd1111) = true := by decide +kernel
theorem cert_D9_odd1111_end :
    (fsub (fimageW 9 [true, true] B_odd1111) col1_9 && funiqueW 9 [true, true] B_odd1111) = true := by decide +kernel
theorem cert_D9_A9_full : fsub (fimageW 9 (List.replicate 9 true) (fullSet 9)) A9_9 = true := by decide +kernel
theorem cert_D9_A9_from_Aw8 : fsub (fimageW 9 (List.replicate 9 true) Aw8_9) A9_9 = true := by decide +kernel
theorem cert_D9_A9_loop : fsub (fimage 9 true A9_9) A9_9 = true := by decide +kernel
theorem cert_D9_A9_zero :
    (fsub (fimageW 9 [false] A9_9) col1_9 && funiqueW 9 [false] A9_9) = true := by decide +kernel

-- 1-block universal reset certificates
theorem cert_D9_reset_mid10_init :
    fsub (fimageW 9 (List.replicate 8 true) (fimageW 9 [true, false] (EA_cap 0))) P_mid10_r8_full = true := by
  decide +kernel
theorem cert_D9_reset_mid10_loop : fsub (fimage 9 true P_mid10_r8_full) P_mid10_r8_full = true := by decide +kernel
theorem cert_D9_reset_mid10_end : fsub (fimageW 9 [false, true, true] P_mid10_r8_full) col1_9 = true := by decide +kernel

-- 6-stage joint capture chain certificates for all 13 capturing families!
theorem cert_D9_E0_eq : E_cap 0 = fullSet 9 := by decide +kernel
theorem cert_D9_E6_col1 : fsub (E_cap 6) col1_9 = true := by decide +kernel
theorem cert_D9_E_mono :
    (List.range 6).all (fun k => fsub (E_cap (k + 1)) (E_cap k)) = true := by decide +kernel
theorem cert_D9_EA_ok :
    (List.range 6).all (fun k =>
      fsub (fimageW 9 (List.replicate 8 false) (E_cap k)) (EA_cap k) &&
      fsub (fimage 9 false (EA_cap k)) (EA_cap k)) = true := by decide +kernel
theorem cert_D9_cap_fixed :
    (List.range 6).all (fun k =>
      capDiodeTails.all (fun t => fsub (fimageW 9 t.bits (EA_cap k)) (E_cap (k + 1)))) = true := by
  decide +kernel
theorem cert_D9_cap_mid10_234 :
    (List.range 6).all (fun k =>
      fsub (fimageW 9 [true, false, true, true, false, true, true] (EA_cap k)) (E_cap (k + 1)) &&
      fsub (fimageW 9 [true, false, true, true, true, false, true, true] (EA_cap k)) (E_cap (k + 1)) &&
      fsub (fimageW 9 [true, false, true, true, true, true, false, true, true] (EA_cap k)) (E_cap (k + 1))) = true := by
  decide +kernel
theorem cert_D9_cap_mid10_r6 :
    (List.range 6).all (fun k =>
      fsub (fimageW 9 (List.replicate 6 true) (fimageW 9 [true, false] (EA_cap k))) (EP6_cap k) &&
      fsub (fimage 9 true (EP6_cap k)) (EP6_cap k) &&
      fsub (fimageW 9 [false, true, true] (EP6_cap k)) (E_cap (k + 1))) = true := by decide +kernel
theorem cert_D9_cap_even1 :
    (List.range 6).all (fun k =>
      fsub (fimageW 9 [false, false] (fimageW 9 [true] (EA_cap k))) (EB1_cap k) &&
      fsub (fimage 9 false (fimage 9 false (EB1_cap k))) (EB1_cap k) &&
      fsub (fimageW 9 [true, true] (EB1_cap k)) (E_cap (k + 1))) = true := by decide +kernel
theorem cert_D9_cap_even11 :
    (List.range 6).all (fun k =>
      fsub (fimageW 9 [false, false] (fimageW 9 [true, true] (EA_cap k))) (EB11_cap k) &&
      fsub (fimage 9 false (fimage 9 false (EB11_cap k))) (EB11_cap k) &&
      fsub (fimageW 9 [true, true] (EB11_cap k)) (E_cap (k + 1))) = true := by decide +kernel
theorem cert_D9_cap_odd1111 :
    (List.range 6).all (fun k =>
      fsub (fimageW 9 [false] (fimageW 9 [true, true, true, true] (EA_cap k))) (EB1111_cap k) &&
      fsub (fimage 9 false (fimage 9 false (EB1111_cap k))) (EB1111_cap k) &&
      fsub (fimageW 9 [true, true] (EB1111_cap k)) (E_cap (k + 1))) = true := by decide +kernel
theorem cert_D9_cap_bridge9 :
    (List.range 6).all (fun k =>
      fsub (fimageW 9 (List.replicate 9 true) (EA_cap k)) A9_9 &&
      fsub (fimageW 9 [false] A9_9) (E_cap (k + 1))) = true := by decide +kernel
theorem cert_D9_EA0_in_full : fsub (EA_cap 0) (fullSet 9) = true := by decide +kernel

theorem DiodeBlock.det {b : DiodeBlock} (hb : b.valid) :
    BlockDet 9 col1_9 col1_9 b.word := by
  have h0 : ∀ q, 8 ≤ q → BlockDet 9 col1_9 Aw8_9 (List.replicate q false) := fun q hq =>
    blockDet_replicate_false_ge (by omega) hq cert_D9_0_init cert_D9_0_uniq cert_D9_0_loop cert_D9_0_col1
  cases b with
  | fixed q t =>
    have ht : fsub (fimageW 9 t.bits Aw8_9) col1_9 = true ∧ funiqueW 9 t.bits Aw8_9 = true := by
      have hmem : t ∈ allDiodeTails := by cases t <;> simp [allDiodeTails]
      have h := List.all_eq_true.mp cert_D9_allFixed t hmem
      exact Bool.and_eq_true _ _ |>.mp h
    exact blockDet_append (h0 q hb) (blockDet_of_funiqueW (by omega) ht.1 ht.2)
  | mid10Run q r =>
    obtain ⟨hq, hr⟩ := hb
    rw [DiodeBlock.word, List.append_assoc, List.append_assoc]
    refine blockDet_append (h0 q hq) ?_
    by_cases hr1 : r = 1
    · subst hr1
      have h := Bool.and_eq_true _ _ |>.mp cert_D9_mid10_r1
      exact blockDet_of_funiqueW (by omega) h.1 h.2
    · by_cases hr2 : r = 2
      · subst hr2
        have h := Bool.and_eq_true _ _ |>.mp cert_D9_mid10_r2
        exact blockDet_of_funiqueW (by omega) h.1 h.2
      · have hr3 : 3 ≤ r := by omega
        have hend := Bool.and_eq_true _ _ |>.mp cert_D9_mid10_r3_end
        refine blockDet_append (blockDet_of_funiqueW (by omega) (B := fimageW 9 [true, false] Aw8_9)
          (by decide +kernel) cert_D9_mid10_pre) ?_
        exact blockDet_append (blockDet_replicate_true_ge hr3 cert_D9_mid10_r3_init cert_D9_mid10_r3_loop)
          (blockDet_of_funiqueW (by omega) hend.1 hend.2)
  | even1 q k =>
    obtain ⟨hq, hk⟩ := hb
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [DiodeBlock.word, List.append_assoc, List.append_assoc,
      show 2 * (k' + 1) = 2 + 2 * k' by omega]
    have hi := Bool.and_eq_true _ _ |>.mp cert_D9_even1_init
    have hl := Bool.and_eq_true _ _ |>.mp cert_D9_even1_loop
    have he := Bool.and_eq_true _ _ |>.mp cert_D9_even1_end
    refine blockDet_append (h0 q hq) ?_
    refine blockDet_append (blockDet_of_funiqueW (by omega) (B := fimageW 9 [true] Aw8_9)
      (by decide +kernel) (by decide +kernel)) ?_
    exact blockDet_append (blockDet_replicate_false_even (by omega) hi.1 hi.2 hl.1 hl.2)
      (blockDet_of_funiqueW (by omega) he.1 he.2)
  | even11 q k =>
    obtain ⟨hq, hk⟩ := hb
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [DiodeBlock.word, List.append_assoc, List.append_assoc,
      show 2 * (k' + 1) = 2 + 2 * k' by omega]
    have hi := Bool.and_eq_true _ _ |>.mp cert_D9_even11_init
    have hl := Bool.and_eq_true _ _ |>.mp cert_D9_even11_loop
    have he := Bool.and_eq_true _ _ |>.mp cert_D9_even11_end
    refine blockDet_append (h0 q hq) ?_
    refine blockDet_append (blockDet_of_funiqueW (by omega) (B := fimageW 9 [true, true] Aw8_9)
      (by decide +kernel) (by decide +kernel)) ?_
    exact blockDet_append (blockDet_replicate_false_even (by omega) hi.1 hi.2 hl.1 hl.2)
      (blockDet_of_funiqueW (by omega) he.1 he.2)
  | odd1111 q k =>
    rw [DiodeBlock.word, List.append_assoc, List.append_assoc,
      show 2 * k + 1 = 1 + 2 * k by omega]
    have hi := Bool.and_eq_true _ _ |>.mp cert_D9_odd1111_init
    have hl := Bool.and_eq_true _ _ |>.mp cert_D9_odd1111_loop
    have he := Bool.and_eq_true _ _ |>.mp cert_D9_odd1111_end
    refine blockDet_append (h0 q hb) ?_
    refine blockDet_append (blockDet_of_funiqueW (by omega) (B := fimageW 9 [true, true, true, true] Aw8_9)
      (by decide +kernel) (by decide +kernel)) ?_
    exact blockDet_append (blockDet_replicate_false_even (by omega) hi.1 hi.2 hl.1 hl.2)
      (blockDet_of_funiqueW (by omega) he.1 he.2)
  | bridge9 q r =>
    obtain ⟨hq, hr⟩ := hb
    rw [DiodeBlock.word, List.append_assoc]
    have hz := Bool.and_eq_true _ _ |>.mp cert_D9_A9_zero
    exact blockDet_append (h0 q hq)
      (blockDet_append (blockDet_replicate_true_ge hr cert_D9_A9_from_Aw8 cert_D9_A9_loop)
        (blockDet_of_funiqueW (by omega) hz.1 hz.2))

theorem DiodeBlock.cap_stage {b : DiodeBlock} (hb : b.valid) (hc : b.capturing)
    {k : Nat} (hk : k < 6) : BlockMaps 9 (E_cap k) (E_cap (k + 1)) b.word := by
  have hEA := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp cert_D9_EA_ok k (List.mem_range.mpr hk))
  have h0 : ∀ q, 8 ≤ q → BlockMaps 9 (E_cap k) (EA_cap k) (List.replicate q false) := fun q hq =>
    blockMaps_replicate_ge hq hEA.1 hEA.2
  cases b with
  | fixed q t =>
    have hmem : t ∈ capDiodeTails := by
      cases t <;> simp [DiodeBlock.capturing, DiodeTail.capturing, capDiodeTails] at hc ⊢
    have hsub := List.all_eq_true.mp (List.all_eq_true.mp cert_D9_cap_fixed k (List.mem_range.mpr hk)) t hmem
    exact blockMaps_append (h0 q hb) (blockMaps_of_fsub hsub)
  | mid10Run q r =>
    obtain ⟨hq, _⟩ := hb
    rw [DiodeBlock.word, List.append_assoc, List.append_assoc]
    refine blockMaps_append (h0 q hq) ?_
    have h234 := List.all_eq_true.mp cert_D9_cap_mid10_234 k (List.mem_range.mpr hk)
    rw [Bool.and_eq_true, Bool.and_eq_true] at h234
    rcases hc with rfl | rfl | rfl | hr6
    · exact blockMaps_of_fsub h234.1.1
    · exact blockMaps_of_fsub h234.1.2
    · exact blockMaps_of_fsub h234.2
    · have hr := List.all_eq_true.mp cert_D9_cap_mid10_r6 k (List.mem_range.mpr hk)
      rw [Bool.and_eq_true, Bool.and_eq_true] at hr
      refine blockMaps_append (blockMaps_of_fsub (B := fimageW 9 [true, false] (EA_cap k)) (by
        have : ∀ j, j < 6 → fsub (fimageW 9 [true, false] (EA_cap j)) (fimageW 9 [true, false] (EA_cap j)) = true := by
          intro j _; unfold fsub; rw [Nat.and_self]; simp
        exact this k hk)) ?_
      exact blockMaps_append (blockMaps_replicate_ge hr6 hr.1.1 hr.1.2) (blockMaps_of_fsub hr.2)
  | even1 q j =>
    obtain ⟨hq, hj⟩ := hb
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [DiodeBlock.word, List.append_assoc, List.append_assoc, show 2 * (j' + 1) = 2 + 2 * j' by omega]
    have he := List.all_eq_true.mp cert_D9_cap_even1 k (List.mem_range.mpr hk)
    rw [Bool.and_eq_true, Bool.and_eq_true] at he
    refine blockMaps_append (h0 q hq) ?_
    refine blockMaps_append (blockMaps_of_fsub (B := fimageW 9 [true] (EA_cap k)) (by
      unfold fsub; rw [Nat.and_self]; simp)) ?_
    exact blockMaps_append (blockMaps_replicate_even he.1.1 he.1.2) (blockMaps_of_fsub he.2)
  | even11 q j =>
    obtain ⟨hq, hj⟩ := hb
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [DiodeBlock.word, List.append_assoc, List.append_assoc, show 2 * (j' + 1) = 2 + 2 * j' by omega]
    have he := List.all_eq_true.mp cert_D9_cap_even11 k (List.mem_range.mpr hk)
    rw [Bool.and_eq_true, Bool.and_eq_true] at he
    refine blockMaps_append (h0 q hq) ?_
    refine blockMaps_append (blockMaps_of_fsub (B := fimageW 9 [true, true] (EA_cap k)) (by
      unfold fsub; rw [Nat.and_self]; simp)) ?_
    exact blockMaps_append (blockMaps_replicate_even he.1.1 he.1.2) (blockMaps_of_fsub he.2)
  | odd1111 q j =>
    rw [DiodeBlock.word, List.append_assoc, List.append_assoc, show 2 * j + 1 = 1 + 2 * j by omega]
    have he := List.all_eq_true.mp cert_D9_cap_odd1111 k (List.mem_range.mpr hk)
    rw [Bool.and_eq_true, Bool.and_eq_true] at he
    refine blockMaps_append (h0 q hb) ?_
    refine blockMaps_append (blockMaps_of_fsub (B := fimageW 9 [true, true, true, true] (EA_cap k)) (by
      unfold fsub; rw [Nat.and_self]; simp)) ?_
    exact blockMaps_append (blockMaps_replicate_even he.1.1 he.1.2) (blockMaps_of_fsub he.2)
  | bridge9 q r =>
    obtain ⟨hq, hr⟩ := hb
    rw [DiodeBlock.word, List.append_assoc]
    have hbr := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp cert_D9_cap_bridge9 k (List.mem_range.mpr hk))
    exact blockMaps_append (h0 q hq)
      (blockMaps_append (blockMaps_replicate_ge hr hbr.1 cert_D9_A9_loop) (blockMaps_of_fsub hbr.2))

theorem diode_stage_advance (k : Nat) (hk : k < 6) :
    ∀ (bs : List DiodeBlock), bs ≠ [] → (∀ b ∈ bs, b.valid ∧ b.capturing) →
      BlockMaps 9 (E_cap k) (E_cap (k + 1)) (bs.map DiodeBlock.word).flatten := by
  intro bs hne hv
  cases bs with
  | nil => exact absurd rfl hne
  | cons b rest =>
    rw [List.map_cons, List.flatten_cons]
    have h1 := b.cap_stage (hv b (by simp)).1 (hv b (by simp)).2 hk
    have hrest : BlockMaps 9 (E_cap (k + 1)) (E_cap (k + 1)) (rest.map DiodeBlock.word).flatten := by
      have hv' : ∀ d ∈ rest, d.valid ∧ d.capturing := fun d hd => hv d (by simp [hd])
      clear h1 hne hv b
      induction rest with
      | nil => intro x i t r he hr _; exact ⟨r, by simpa using he, hr⟩
      | cons c cs ih =>
        rw [List.map_cons, List.flatten_cons]
        have hself : BlockMaps 9 (E_cap (k + 1)) (E_cap (k + 1)) c.word := by
          by_cases hk5 : k + 1 < 6
          · have hmono := List.all_eq_true.mp cert_D9_E_mono (k + 1) (List.mem_range.mpr hk5)
            exact blockMaps_weaken (fsub_self _) hmono
              (c.cap_stage (hv' c (by simp)).1 (hv' c (by simp)).2 hk5)
          · have hk6 : k + 1 = 6 := by omega
            rw [hk6]
            have hle : fsub (E_cap 6) (E_cap 5) = true :=
              List.all_eq_true.mp cert_D9_E_mono 5 (List.mem_range.mpr (by omega))
            exact blockMaps_weaken hle (fsub_self _)
              (c.cap_stage (hv' c (by simp)).1 (hv' c (by simp)).2 (k := 5) (by omega))
        exact blockMaps_append hself (ih (fun d hd => hv' d (by simp [hd])))
    exact blockMaps_append h1 hrest

/-- **Headline 7 (Unified 13-family white-diode infinite mixture grammar, all `q_i ≥ 8`, no `≥ 17` gap):**
Every nonempty periodic mixture of the 13 capturing multi-block families (arbitrary block count,
order, independent `q_i ≥ 8`, independent `k_i, r_i`) is excluded at every column of every
configuration with a leftmost black cell. -/
theorem not_eventually_diode_capturing_mixture_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (bs : List DiodeBlock) (hne : bs ≠ []) (hv : ∀ b ∈ bs, b.valid ∧ b.capturing) :
    ¬ EventuallyWord x i (bs.map DiodeBlock.word).flatten := by
  let W := (bs.map DiodeBlock.word).flatten
  have hpos : 0 < W.length := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons b rest =>
      simp only [W, List.map_cons, List.flatten_cons, List.length_append]
      have := b.word_pos; omega
  have hcap6 : BlockMaps 9 (E_cap 0) (E_cap 6) (List.replicate 6 W).flatten := by
    rw [show (6 : Nat) = 1 + (1 + (1 + (1 + (1 + 1)))) by rfl]
    repeat rw [replicate_add, List.flatten_append]
    simp only [List.replicate_one, List.flatten_singleton]
    exact blockMaps_append (diode_stage_advance 0 (by omega) bs hne hv)
      (blockMaps_append (diode_stage_advance 1 (by omega) bs hne hv)
        (blockMaps_append (diode_stage_advance 2 (by omega) bs hne hv)
          (blockMaps_append (diode_stage_advance 3 (by omega) bs hne hv)
            (blockMaps_append (diode_stage_advance 4 (by omega) bs hne hv)
              (diode_stage_advance 5 (by omega) bs hne hv)))))
  have hcap : BlockMaps 9 (fullSet 9) col1_9 (List.replicate 6 W).flatten := by
    rw [← cert_D9_E0_eq]
    exact blockMaps_weaken (by unfold fsub; rw [Nat.and_self]; simp) cert_D9_E6_col1 hcap6
  have hdet : BlockDet 9 col1_9 col1_9 W :=
    blockDet_flatten _ (fun w hw => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      exact c.det (hv c hc).1)
  exact not_eventuallyWord_of_capture_and_det hlo hzero i hpos hcap hdet

theorem DiodeBlock.reset_captures {b : DiodeBlock} (hb : b.valid) (hr : b.resets) :
    BlockMaps 9 (fullSet 9) col1_9 b.word := by
  have hEA0 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp cert_D9_EA_ok 0 (List.mem_range.mpr (by omega)))
  rw [cert_D9_E0_eq] at hEA0
  cases b with
  | bridge9 q r =>
    obtain ⟨hq, hr9⟩ := hb
    rw [DiodeBlock.word, List.append_assoc]
    have hz := Bool.and_eq_true _ _ |>.mp cert_D9_A9_zero
    exact blockMaps_append
      (blockMaps_weaken (by unfold fsub; rw [Nat.and_self]; simp) cert_D9_EA0_in_full
        (blockMaps_replicate_ge hq hEA0.1 hEA0.2))
      (blockMaps_append (blockMaps_replicate_ge hr9 cert_D9_A9_full cert_D9_A9_loop)
        (blockMaps_of_fsub hz.1))
  | mid10Run q r =>
    obtain ⟨hq, _⟩ := hb
    have hr8 : 8 ≤ r := hr
    rw [DiodeBlock.word, List.append_assoc, List.append_assoc]
    refine blockMaps_append (blockMaps_replicate_ge hq hEA0.1 hEA0.2) ?_
    refine blockMaps_append (blockMaps_of_fsub (B := fimageW 9 [true, false] (EA_cap 0)) (by
      unfold fsub; rw [Nat.and_self]; simp)) ?_
    exact blockMaps_append (blockMaps_replicate_ge hr8 cert_D9_reset_mid10_init cert_D9_reset_mid10_loop)
      (blockMaps_of_fsub cert_D9_reset_mid10_end)
  | fixed _ _ | even1 _ _ | even11 _ _ | odd1111 _ _ => exact False.elim hr

theorem blockMaps_full_any (K : Nat) (w : List Bool) :
    BlockMaps K (fullSet K) (fullSet K) w := by
  intro x i t r he _ _
  have he' := enc_encRow (x := x) K (t + w.length) i
  refine ⟨encRow x (t + w.length) i K, he', ?_⟩
  unfold fullSet; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true he'.1

theorem diode_reset_list_captures :
    ∀ (bs : List DiodeBlock), (∀ b ∈ bs, b.valid) → (∃ b ∈ bs, b.resets) →
      BlockMaps 9 (fullSet 9) col1_9 (bs.map DiodeBlock.word).flatten
  | [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | b :: rest, hv, hres => by
    rw [List.map_cons, List.flatten_cons]
    by_cases hbr : b.resets
    · refine blockMaps_append (b.reset_captures (hv b (by simp)) hbr) ?_
      have hdet := blockDet_flatten (rest.map DiodeBlock.word) (fun w hw => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
        exact c.det (hv c (by simp [hc])))
      obtain ⟨_, hm⟩ := hdet
      intro x i t r he hr hru
      exact (hm x i t r he hr hru).1
    · have hres' : ∃ c ∈ rest, c.resets := by
        obtain ⟨c, hc, hcr⟩ := hres
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact absurd hcr hbr
        · exact ⟨c, hrest, hcr⟩
      exact blockMaps_append (blockMaps_full_any 9 b.word)
        (diode_reset_list_captures rest (fun c hc => hv c (by simp [hc])) hres')

/-- **Headline 8 (Extended 20-family white-diode mixture with `1`-block reset):**
Every nonempty periodic mixture of ALL `20` preserving families (including `1010101`, `1111`,
`11101`, `101011`, `1001111`, `1101011`, and `0^q 10 1^r 011` for all `r ≥ 1`, all `q ≥ 8`)
containing at least one `1`-block reset (`0^q 1^r 0` with `r ≥ 9` or `0^q 10 1^r 011` with
`r ≥ 8`) is excluded at every column of every configuration with a leftmost black cell. -/
theorem not_eventually_diode_reset_mixture_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (bs : List DiodeBlock) (hv : ∀ b ∈ bs, b.valid) (hres : ∃ b ∈ bs, b.resets) :
    ¬ EventuallyWord x i (bs.map DiodeBlock.word).flatten := by
  have hne : bs ≠ [] := by rintro rfl; obtain ⟨_, hm, _⟩ := hres; simp at hm
  have hpos : 0 < (bs.map DiodeBlock.word).flatten.length := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons b rest =>
      simp only [List.map_cons, List.flatten_cons, List.length_append]
      have := b.word_pos; omega
  have hcap : BlockMaps 9 (fullSet 9) col1_9 (List.replicate 1 (bs.map DiodeBlock.word).flatten).flatten := by
    rw [List.replicate_one, List.flatten_singleton]
    exact diode_reset_list_captures bs hv hres
  have hdet : BlockDet 9 col1_9 col1_9 (bs.map DiodeBlock.word).flatten :=
    blockDet_flatten _ (fun w hw => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      exact c.det (hv c hc))
  exact not_eventuallyWord_of_capture_and_det hlo hzero i hpos hcap hdet

/-! ## Section 5: Clean two-parameter and showcase specializations -/

/-- **Headline 9 (`0^q 10 1^r 011` for all `q ≥ 8` and `r ∈ {2, 3, 4} ∨ 6 ≤ r`):** -/
theorem not_eventually_mid10Run_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (q r : Nat) (hq : 8 ≤ q) (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ 6 ≤ r) :
    ¬ EventuallyWord x i (List.replicate q false ++ [true, false] ++ List.replicate r true ++ [false, true, true]) := by
  have hr1 : 1 ≤ r := by rcases hr with rfl | rfl | rfl | h <;> omega
  have h := not_eventually_diode_capturing_mixture_leftFinite hlo hzero i [.mid10Run q r] (by simp)
    (fun b hb => by simp at hb; subst hb; exact ⟨⟨hq, hr1⟩, hr⟩)
  simpa [DiodeBlock.word] using h

/-- **Headline 10 (`0^q 1 0^(2k) 11` for all `q ≥ 8, k ≥ 1`):** -/
theorem not_eventually_even1_diode_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (q k : Nat) (hq : 8 ≤ q) (hk : 1 ≤ k) :
    ¬ EventuallyWord x i (List.replicate q false ++ [true] ++ List.replicate (2 * k) false ++ [true, true]) := by
  have h := not_eventually_diode_capturing_mixture_leftFinite hlo hzero i [.even1 q k] (by simp)
    (fun b hb => by simp at hb; subst hb; exact ⟨⟨hq, hk⟩, trivial⟩)
  simpa [DiodeBlock.word] using h

/-- **Headline 11 (`0^q 11 0^(2k) 11` for all `q ≥ 8, k ≥ 1`):** -/
theorem not_eventually_even11_diode_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (q k : Nat) (hq : 8 ≤ q) (hk : 1 ≤ k) :
    ¬ EventuallyWord x i (List.replicate q false ++ [true, true] ++ List.replicate (2 * k) false ++ [true, true]) := by
  have h := not_eventually_diode_capturing_mixture_leftFinite hlo hzero i [.even11 q k] (by simp)
    (fun b hb => by simp at hb; subst hb; exact ⟨⟨hq, hk⟩, trivial⟩)
  simpa [DiodeBlock.word] using h

/-- **Headline 12 (`0^q 1111 0^(2k+1) 11` for all `q ≥ 8, k ≥ 0`):** -/
theorem not_eventually_odd1111_diode_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (q k : Nat) (hq : 8 ≤ q) :
    ¬ EventuallyWord x i (List.replicate q false ++ [true, true, true, true] ++ List.replicate (2 * k + 1) false ++ [true, true]) := by
  have h := not_eventually_diode_capturing_mixture_leftFinite hlo hzero i [.odd1111 q k] (by simp)
    (fun b hb => by simp at hb; subst hb; exact ⟨hq, trivial⟩)
  simpa [DiodeBlock.word] using h

/-- **Headline 13 (Single-seed center corollary for the 13-family white-diode mixture):** -/
theorem not_eventually_diode_capturing_mixture_center (bs : List DiodeBlock) (hne : bs ≠ [])
    (hv : ∀ b ∈ bs, b.valid ∧ b.capturing) :
    ¬ Rule30StripCertificates.EventuallyWord (bs.map DiodeBlock.word).flatten :=
  not_eventuallyWord_center_of_leftFinite fun _ _ hlo hzero i =>
    not_eventually_diode_capturing_mixture_leftFinite hlo hzero i bs hne hv

/-- **Headline 14 (Showcase corollary: `0^q 1010101` (`q ≥ 8`) mixed with any `1`-block reset):** -/
theorem not_eventually_1010101_with_reset_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (q1 q2 r : Nat) (hq1 : 8 ≤ q1) (hq2 : 8 ≤ q2) (hr : 9 ≤ r) :
    ¬ EventuallyWord x i
      (List.replicate q1 false ++ [true, false, true, false, true, false, true] ++
       List.replicate q2 false ++ List.replicate r true ++ [false]) := by
  have h := not_eventually_diode_reset_mixture_leftFinite hlo hzero i
    [.fixed q1 .t1010101, .bridge9 q2 r]
    (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hq1
      · simp at hb'; subst hb'; exact ⟨hq2, hr⟩)
    ⟨.bridge9 q2 r, by simp, trivial⟩
  simpa [DiodeBlock.word, DiodeTail.bits, List.append_assoc] using h

end Rule30ShieldDiodeMixtures
end Ruliology.CellularAutomata
