module

public import Ruliology.CellularAutomata.Rule30Mixed1011
public import Ruliology.CellularAutomata.Rule30ShieldDiodeMixtures
public import Ruliology.CellularAutomata.Rule30WhitePad10111
public import Ruliology.CellularAutomata.Rule30WhiteEndNine
public import Ruliology.CellularAutomata.Rule30WhiteRunEight
public import Ruliology.CellularAutomata.Rule30WordRotation
public import Ruliology.CellularAutomata.Rule30White17Runs
public import Ruliology.CellularAutomata.Rule30GrammarRuns
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30MixedWhitePadding
public import Ruliology.CellularAutomata.Rule30EndingsOfEveryLength
public import Ruliology.CellularAutomata.Rule30BlocksBeforeWhite
public import Ruliology.CellularAutomata.Rule30ParametricStripCertificates
public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30StratifiedStripCertificates
public import Ruliology.CellularAutomata.Rule30FiveTailReduction
public import Ruliology.CellularAutomata.Rule30SixTailReduction
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedStratifiedShort
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedStratifiedSix
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedLayered110001
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedLayeredA
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedLayeredB
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedTreesLong
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedTreesShort
public import Ruliology.CellularAutomata.Rule30Certificates.Padded110001Clock
public import Ruliology.CellularAutomata.Rule30Certificates.Padded110001Ten
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedTrees101101
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedTrees1101001
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedTrees111011
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedTrees1100001
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedTreesCopies
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedTreesEight
public import Ruliology.CellularAutomata.Rule30Certificates.PaddedTreesEightEarly

/-!
# Padded words: one bound for every tail

The center column of the single seed is never eventually the repeating word `0^r u`, a white run
of length `r` followed by a tail `u`, once `r` reaches a bound that depends on `u`.
`paddedBound u` combines bit-parallel parametric strip certificates (`fparamStripCert`, checked by
the kernel with `decide +kernel` on strips of width `6` to `14`), stratified strip certificates
from `Rule30StratifiedStripCertificates`, and a left-finite lift of the `W(17)` ranked-envelope
theorem (`not_eventually_long_white_runs_leftmost`) and strip trees (`Rule30StripTrees`) to lower the
bounds:

- Every tail `u` with `u.length ≤ 4` satisfies `paddedBound u ≤ 17`, and is excluded for every
  `r ≥ 17` across every column of every left-finite configuration (`no_short_tail_leftFinite_17`,
  `no_padded_word_len_le_4_ge_17`).
- The five-cell black-ended cores have bounds `8` (`10011`, `11101`, `11111`), `9` (`10111`,
  `10001`, `11011`), `18` (`11001`) and `24` (`10101`).
- Every tail with at most six cells is excluded for `r ≥ 24` in every column of every left-finite
  configuration (`no_six_tail_leftFinite_24`).
- Every tail with at most eight cells is excluded for `r ≥ 33` in every column of every left-finite
  configuration (`no_eight_tail_leftFinite_33`), and has `paddedBound u ≤ 33`
  (`paddedBound_le_33_of_len_le_8`). The bounds of the 96 black-ended tails of seven and eight cells are
  in `eightBounds`, each for every column of every left-finite configuration (`excluded_eight`). They
  lie between `6` and `33`; only `1100001` has a bound above `30`.
- The white runs may differ from block to block: for a tail `u` of at most eight cells, every repeating list
  of blocks `0^r u` with all `r ≥ 33` is excluded (`no_eight_tail_blocks`). `excluded_blocks_of_fparam` proves
  this for every tail that passes `fparamStripCert`, so most tails need no stored data.
- The sixteen six-cell black-ended cores have bounds from `7` to `20` (`sharpenedCoreBound_le_20`),
  and each is excluded at its bound in every column of every left-finite configuration
  (`no_six_core_leftFinite`, `no_six_core_leftFinite_22`; centre column: `no_six_core_ge_22`).
  The bounds are `7` (`101011`), `8` (`110011`), `9` (`101001`, `101111`, `110111`, `111011`), `10`
  (`110001`), `11` (`101101`), `13` (`100011`), `14` (`110101`, `111111`), `15` (`111001`), `16`
  (`100101`), `17` (`100001`, `100111`) and `20` (`111101`).
- Lists of blocks `0^r u` with different `r` are excluded for `10101` (`r ≥ 24`), `10001` and
  `11011001` (`r ≥ 9`), `101111111001` and `101111111011` (`r ≥ 5`), by `excluded_blocks_10101` and
  its companions. One repeating word `0^r u` is excluded for `11011001` from `r = 8`, for
  `101111111001` from `r = 2` and for `101111111011` from `r = 3` on.
- `0^q 1011` is excluded for `q ≥ 7` in every column of every left-finite configuration
  (`Rule30Mixed1011.no_single`). The same bound feeds `no_padded_word` through `sharpenedCoreBound`.
- `0^q 1111` is excluded for `q ≥ 7` in every column of every left-finite configuration
  (`Rule30Certificates.PaddedStratifiedShort.not_eventually_0q_1111_ge7`).
- `101111011` has bound `6` (`Rule30ShieldDiodeMixtures`), other pure black tails `1^k` (`k ≥ 9`) have
  `17`, and all other tails of length `N ≥ 9` use `longTailBound N` (`48` for `N ≤ 10`, linear up to `N = 1000000`), which
  excludes them in every column of every left-finite configuration (`excluded_longTailBound`).
- A tail of any length `N` that no row black on `B + 1` cells can stand beside is excluded from `7 ⌈N / 2⌉ + 1 + max B (2 ⌈N / 2⌉ + 1)` white ticks
  on (`Rule30EndingsOfEveryLength`, `paddedBound_le_safe`, `excluded_tailBound`). The bound uses this for the tails that pass the finite check
  `Safe` there, for `B = 15` or `118`; they are called harmless below.
- Every tail of `N ≤ 300` cells has `paddedBound u ≤ 17 N / 2 + 38`, and `paddedBound u ≤ 23 N / 2` if `2 ≤ N` (`paddedBound_le_linear`).
- If a column of a left-finite configuration has a period `P ≤ 3762` from some tick on, every white run there has fewer than `23 P / 25` ticks
  (`white_run_lt_of_period`; `no_period_with_long_white_run` for every `P`).
- Every tail `u` satisfies `6 ≤ paddedBound u` (`six_le_paddedBound`).
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PaddedWords

open Rule30Jen Rule30Prize Rule30Realization Rule30PeriodTwoSideways
open Rule30FiniteConfigs Rule30FiniteMaskedJen
open Rule30StripCertificates Rule30RunEnvelopes Rule30FastImage
open Rule30ParametricStripCertificates Rule30WordRotation
open Rule30FiveTailReduction Rule30SixTailReduction

/-! ## Part 1: Bit-Parallel Parametric Strip Certificates (`fparamStripCert`) -/

/-- `O(1)` bitwise subset check: every bit set in `A` is also set in `B`. -/
def fsubsetB (A B : Nat) : Bool :=
  (A &&& B) == A

theorem fsubsetB_spec {A B : Nat} (h : fsubsetB A B = true) {r : Nat} (hr : A.testBit r = true) :
    B.testBit r = true := by
  have heq : A &&& B = A := beq_iff_eq.mp h
  have hbit := congrArg (fun n : Nat => n.testBit r) heq
  rw [Nat.testBit_and, hr, Bool.true_and] at hbit
  exact hbit

/-- `O(1)` check that every `r < 2 ^ K` in `S` has bit `0` equal to `false` (using `bm 0 K`). -/
def fcolConst0 (K S : Nat) : Bool :=
  (S &&& fullSet K &&& bm 0 K) == 0

/-- `O(1)` check that every `r < 2 ^ K` in `S` has bit `0` equal to `true` (using `bm 0 K`). -/
def fcolConst1 (K S : Nat) : Bool :=
  (S &&& (fullSet K ^^^ bm 0 K)) == 0

theorem fcolConst0_spec {K S r : Nat} (h : fcolConst0 K S = true) (hr : r < 2 ^ K)
    (hS : S.testBit r = true) : r.testBit 0 = false := by
  have heq : S &&& fullSet K &&& bm 0 K = 0 := beq_iff_eq.mp h
  have hbit := congrArg (fun n : Nat => n.testBit r) heq
  rw [Nat.testBit_and, Nat.testBit_and, hS, testBit_fullSet, testBit_bm] at hbit
  cases hb : r.testBit 0
  · rfl
  · simp [hr, hb] at hbit

theorem fcolConst1_spec {K S r : Nat} (h : fcolConst1 K S = true) (hr : r < 2 ^ K)
    (hS : S.testBit r = true) : r.testBit 0 = true := by
  have heq : S &&& (fullSet K ^^^ bm 0 K) = 0 := beq_iff_eq.mp h
  have hbit := congrArg (fun n : Nat => n.testBit r) heq
  rw [Nat.testBit_and, Nat.testBit_xor, hS, testBit_fullSet, testBit_bm] at hbit
  cases hb : r.testBit 0
  · simp [hr, hb] at hbit
  · rfl

/-- Bit-parallel word application via `Rule30FastImage.fimage`. -/
def fapplyWord (K : Nat) : List Bool → Nat → Nat
  | [], S => S
  | a :: u, S => fapplyWord K u (fimage K a S)

theorem encAt_fapplyWord {x : Int → Bool} {K : Nat} {j : Int} :
    ∀ (u : List Bool) (t r S : Nat), EncAt x K t j r → S.testBit r = true →
      (∀ s, s < u.length → evol x (t + s) j = u.getD s false) →
      ∃ r', EncAt x K (t + u.length) j r' ∧ (fapplyWord K u S).testBit r' = true
  | [], t, r, S, he, hS, _ => ⟨r, he, hS⟩
  | a :: u, t, r, S, he, hS, hu => by
    have ha : evol x t j = a := by simpa using hu 0 (by simp)
    have he1 := encAt_step he
    rw [ha] at he1
    have hS1 : (fimage K a S).testBit (stripStep K a (evol x t (j + 1 + K)) r) = true :=
      fimage_mem he.1 hS (evol x t (j + 1 + K))
    obtain ⟨r', he', hS'⟩ := encAt_fapplyWord u (t + 1) _ _ he1 hS1 (fun s hs => by
      have := hu (s + 1) (by simp; omega)
      rw [show t + (s + 1) = t + 1 + s by omega] at this
      simpa using this)
    refine ⟨r', ?_, hS'⟩
    rw [show t + (a :: u).length = t + 1 + u.length by simp; omega]
    exact he'

/-- Iterate `S ↦ S ||| fimage K a S` up to `m` steps with early fixed-point exit. -/
def fcloseIter (K : Nat) (a : Bool) : Nat → Nat → Nat
  | 0, S => S
  | m + 1, S =>
    let S' := S ||| fimage K a S
    if S' == S then S else fcloseIter K a m S'

theorem testBit_fcloseIter (K : Nat) (a : Bool) :
    ∀ (m S r : Nat), S.testBit r = true → (fcloseIter K a m S).testBit r = true
  | 0, _, _, h => h
  | m + 1, S, r, h => by
    unfold fcloseIter
    dsimp only
    split
    · exact h
    · refine testBit_fcloseIter K a m (S ||| fimage K a S) r ?_
      rw [Nat.testBit_or, h, Bool.true_or]

def fiterAtLeast (K : Nat) (a : Bool) (n0 S : Nat) : Nat :=
  fcloseIter K a (2 ^ K) (fapplyWord K (List.replicate n0 a) S)

def fabsPeriod (K : Nat) (a : Bool) (r0 : Nat) (u : List Bool) (S : Nat) : Nat :=
  fapplyWord K u (fiterAtLeast K a r0 S)

def fiterAbsPeriod (K : Nat) (a : Bool) (r0 : Nat) (u : List Bool) : Nat → Nat → Nat
  | 0, S => S
  | k + 1, S => fiterAbsPeriod K a r0 u k (fabsPeriod K a r0 u S)

def fwarmupClosed (K : Nat) (a : Bool) (r0 : Nat) (u : List Bool) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, S =>
    let T := fiterAtLeast K a r0 S
    fsubsetB (fimage K a T) T && fwarmupClosed K a r0 u k (fapplyWord K u T)

def frunPhasesForced (K : Nat) (a : Bool) (r0 S0 : Nat) : Bool :=
  let Ttail := fiterAtLeast K a (r0 - 1) S0
  a || (fsubsetB (fimage K a Ttail) Ttail &&
    (List.range (r0 - 1)).all (fun φ =>
      let P := fapplyWord K (List.replicate φ a) S0
      fcolConst0 K P || fcolConst1 K P) &&
    (fcolConst0 K Ttail || fcolConst1 K Ttail))

theorem frunPhasesForced_of_ne_true {K : Nat} {a : Bool} {r0 S0 : Nat}
    (h : frunPhasesForced K a r0 S0 = true) (hna : ¬ a = true) :
    let Ttail := fiterAtLeast K a (r0 - 1) S0
    fsubsetB (fimage K a Ttail) Ttail = true ∧
      ((List.range (r0 - 1)).all fun φ =>
        let P := fapplyWord K (List.replicate φ a) S0
        fcolConst0 K P || fcolConst1 K P) = true ∧
      (fcolConst0 K Ttail || fcolConst1 K Ttail) = true := by
  unfold frunPhasesForced at h
  cases a
  · simp only [Bool.false_or, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · exact absurd rfl hna

/-- Bit-parallel parametric strip certificate for `List.replicate r a ++ u` (`r ≥ r0`). -/
def fparamStripCert (a : Bool) (r0 : Nat) (u : List Bool) (K k : Nat) : Bool :=
  let S0 := fiterAbsPeriod K a r0 u k (fullSet K)
  let T0 := fiterAtLeast K a r0 S0
  fwarmupClosed K a r0 u k (fullSet K) &&
    fsubsetB (fimage K a T0) T0 &&
    fsubsetB (fapplyWord K u T0) S0 &&
    frunPhasesForced K a r0 S0 &&
    (List.range u.length).all (fun ψ =>
      let P := fapplyWord K (u.take ψ) T0
      u.getD ψ false || fcolConst0 K P || fcolConst1 K P)

theorem encAt_fstay_closed {x : Int → Bool} {K : Nat} {j : Int} {a : Bool} {T : Nat}
    (hclosed : fsubsetB (fimage K a T) T = true) :
    ∀ (m t r : Nat), EncAt x K t j r → T.testBit r = true →
      (∀ s, s < m → evol x (t + s) j = a) →
      ∃ r', EncAt x K (t + m) j r' ∧ T.testBit r' = true
  | 0, t, r, he, hT, _ => ⟨r, he, hT⟩
  | m + 1, t, r, he, hT, ha => by
    have ha0 : evol x t j = a := by simpa using ha 0 (by omega)
    have he1 := encAt_step he
    rw [ha0] at he1
    have himg : (fimage K a T).testBit (stripStep K a (evol x t (j + 1 + K)) r) = true :=
      fimage_mem he.1 hT (evol x t (j + 1 + K))
    have hsub := fsubsetB_spec hclosed himg
    obtain ⟨r', he', hT'⟩ := encAt_fstay_closed hclosed m (t + 1) _ he1 hsub (fun s hs => by
      have := ha (s + 1) (by omega)
      rwa [show t + (s + 1) = t + 1 + s by omega] at this)
    rw [show t + (m + 1) = t + 1 + m by omega]
    exact ⟨r', he', hT'⟩

theorem encAt_fiterAtLeast {x : Int → Bool} {K : Nat} {j : Int} {a : Bool} {n0 n t r S : Nat}
    (hn : n0 ≤ n) (hclosed : fsubsetB (fimage K a (fiterAtLeast K a n0 S)) (fiterAtLeast K a n0 S) = true)
    (he : EncAt x K t j r) (hS : S.testBit r = true)
    (ha : ∀ s, s < n → evol x (t + s) j = a) :
    ∃ r', EncAt x K (t + n) j r' ∧ (fiterAtLeast K a n0 S).testBit r' = true := by
  obtain ⟨r1, he1, hS1⟩ := encAt_fapplyWord (List.replicate n0 a) t r S he hS (fun s hs => by
    rw [List.length_replicate] at hs
    rw [ha s (by omega), getD_replicate a n0 s hs])
  rw [List.length_replicate] at he1
  have hT1 : (fiterAtLeast K a n0 S).testBit r1 = true :=
    testBit_fcloseIter K a (2 ^ K) _ r1 hS1
  obtain ⟨r', he', hT'⟩ := encAt_fstay_closed hclosed (n - n0) (t + n0) r1 he1 hT1 (fun s hs => by
    have := ha (n0 + s) (by omega)
    rwa [show t + (n0 + s) = t + n0 + s by omega] at this)
  rw [show t + n0 + (n - n0) = t + n by omega] at he'
  exact ⟨r', he', hT'⟩

theorem encAt_fabsPeriod {x : Int → Bool} {K : Nat} {j : Int} {a : Bool} {r0 r : Nat}
    {u : List Bool} {t r_st S : Nat} (hr : r0 ≤ r)
    (hclosed : fsubsetB (fimage K a (fiterAtLeast K a r0 S)) (fiterAtLeast K a r0 S) = true)
    (he : EncAt x K t j r_st) (hS : S.testBit r_st = true)
    (hw : ∀ s, s < r + u.length →
      evol x (t + s) j = (List.replicate r a ++ u).getD s false) :
    ∃ r', EncAt x K (t + (r + u.length)) j r' ∧ (fabsPeriod K a r0 u S).testBit r' = true := by
  obtain ⟨r1, he1, hT1⟩ := encAt_fiterAtLeast hr hclosed he hS (fun s hs => by
    rw [hw s (by omega), getD_replicate_append_left a u r s hs])
  obtain ⟨r', he', hS'⟩ := encAt_fapplyWord u (t + r) r1 (fiterAtLeast K a r0 S) he1 hT1
    (fun s hs => by
      have := hw (r + s) (by omega)
      rw [show t + (r + s) = t + r + s by omega, getD_replicate_append_right a u r s] at this
      exact this)
  rw [show t + r + u.length = t + (r + u.length) by omega] at he'
  exact ⟨r', he', hS'⟩

theorem encAt_fiterAbsPeriod {x : Int → Bool} {K : Nat} {j : Int} {a : Bool} {r0 r : Nat}
    (u : List Bool) (hr : r0 ≤ r) :
    ∀ (k t r_st S : Nat), fwarmupClosed K a r0 u k S = true →
      EncAt x K t j r_st → S.testBit r_st = true →
      (∀ m s, m < k → s < r + u.length →
        evol x (t + m * (r + u.length) + s) j = (List.replicate r a ++ u).getD s false) →
      ∃ r', EncAt x K (t + k * (r + u.length)) j r' ∧
        (fiterAbsPeriod K a r0 u k S).testBit r' = true
  | 0, t, r_st, S, _, he, hS, _ => ⟨r_st, by simpa using he, hS⟩
  | k + 1, t, r_st, S, hwc, he, hS, hw => by
    unfold fwarmupClosed at hwc
    rw [Bool.and_eq_true] at hwc
    obtain ⟨r1, he1, hS1⟩ := encAt_fabsPeriod hr hwc.1 he hS (fun s hs => by
      simpa using hw 0 s (by omega) hs)
    obtain ⟨r', he', hS'⟩ := encAt_fiterAbsPeriod u hr k (t + (r + u.length)) r1
      (fabsPeriod K a r0 u S) hwc.2 he1 hS1 (fun m s hm hs => by
        rw [show t + (r + u.length) + m * (r + u.length) + s =
          t + (m + 1) * (r + u.length) + s by rw [Nat.succ_mul]; omega]
        exact hw (m + 1) s (by omega) hs)
    refine ⟨r', ?_, hS'⟩
    rw [show t + (k + 1) * (r + u.length) =
      t + (r + u.length) + k * (r + u.length) by rw [Nat.succ_mul]; omega]
    exact he'

/-- Soundness of bit-parallel parametric strip certificates (`fparamStripCert`):
if `fparamStripCert a r0 u K k = true`, then for every `r ≥ r0`, no column `j` of `evol x`
(for any configuration `x` with a leftmost black cell) is eventually `List.replicate r a ++ u`. -/
theorem not_eventually_fparam_word_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (a : Bool) (r0 : Nat) (u : List Bool) (K k : Nat)
    (hK : 1 ≤ K) (hr0 : 1 ≤ r0) (hcert : fparamStripCert a r0 u K k = true) :
    ∀ r, r0 ≤ r → ¬ EventuallyWordAt x j (List.replicate r a ++ u) := by
  intro r hr ⟨T, hT⟩
  let w := List.replicate r a ++ u
  have hwlen : w.length = r + u.length := by simp [w]
  have hwpos : 0 < w.length := by rw [hwlen]; omega
  unfold fparamStripCert at hcert
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨hwc, hT0closed⟩, hsub⟩, hrunForce⟩, huForce⟩ := hcert
  have hblock : ∀ m s, s < r + u.length →
      evol x (T + m * (r + u.length) + s) j = w.getD s false := by
    intro m s hs
    have hs' : s < w.length := by rw [hwlen]; exact hs
    rw [hT _ (by omega), ← hwlen, show T + m * w.length + s - T = s + m * w.length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs']
  have hcper : ∀ t, T ≤ t → evol x (t + w.length) j = evol x t j := by
    intro t ht
    rw [hT t ht, hT (t + w.length) (by omega), show t + w.length - T = (t - T) + w.length by omega,
      Nat.add_mod_right]
  let S0 := fiterAbsPeriod K a r0 u k (fullSet K)
  let T0 := fiterAtLeast K a r0 S0
  let Ttail := fiterAtLeast K a (r0 - 1) S0
  have hstart : ∃ r_st, EncAt x K (T + k * (r + u.length)) j r_st ∧ S0.testBit r_st = true := by
    have h0 := encAt_encRowAt x K T j
    have hfull : (fullSet K).testBit (encRowAt x T j K) = true := by
      unfold fullSet; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h0.1
    exact encAt_fiterAbsPeriod u hr k T _ (fullSet K) hwc h0 hfull (fun m s _ hs => hblock m s hs)
  have hinv : ∀ m, ∃ r_st, EncAt x K (T + (k + m) * (r + u.length)) j r_st ∧
      S0.testBit r_st = true := by
    intro m
    induction m with
    | zero => simpa using hstart
    | succ m ih =>
      obtain ⟨r_st, he, hS⟩ := ih
      obtain ⟨r', he', hS'⟩ := encAt_fabsPeriod hr hT0closed he hS (fun s hs => hblock (k + m) s hs)
      refine ⟨r', ?_, fsubsetB_spec hsub hS'⟩
      have hm : (k + (m + 1)) * (r + u.length) =
          (k + m) * (r + u.length) + (r + u.length) := by
        rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.succ_mul]
      rw [hm, ← Nat.add_assoc]
      exact he'
  let g : Nat → Bool := fun φ =>
    if φ < r0 - 1 then
      a || !fcolConst0 K (fapplyWord K (List.replicate φ a) S0)
    else if φ < r then
      a || !fcolConst0 K Ttail
    else
      u.getD (φ - r) false || !fcolConst0 K (fapplyWord K (u.take (φ - r)) T0)
  have hform : ∀ t, T + k * w.length ≤ t → orCol x j t = g ((t - T) % w.length) := by
    intro t ht
    have hφ : (t - T) % w.length < w.length := Nat.mod_lt _ hwpos
    generalize hφdef : (t - T) % w.length = φ at hφ
    let m := (t - T) / w.length - k
    have hdec : t = T + (k + m) * (r + u.length) + φ := by
      have hd := Nat.div_add_mod (t - T) w.length
      have hq : k ≤ (t - T) / w.length := (Nat.le_div_iff_mul_le hwpos).2 (by omega)
      rw [hφdef] at hd
      rw [← hwlen, show k + m = (t - T) / w.length by omega, Nat.mul_comm]
      omega
    obtain ⟨r_st, he, hS⟩ := hinv m
    unfold orCol g
    rw [hT t (by omega), hφdef]
    by_cases h1 : φ < r0 - 1
    · simp only [h1, ↓reduceIte]
      have hcenter : w.getD φ false = a := getD_replicate_append_left a u r φ (by omega)
      rw [hcenter]
      by_cases ha : a = true
      · rw [ha, Bool.true_or, Bool.true_or]
      · obtain ⟨_, hpref, _⟩ := frunPhasesForced_of_ne_true hrunForce ha
        have haf : a = false := Bool.eq_false_iff.mpr ha
        obtain ⟨r', he', hS'⟩ := encAt_fapplyWord (List.replicate φ a) _ r_st S0 he hS
          (fun s hs => by
            rw [List.length_replicate] at hs
            rw [hblock (k + m) s (by omega), getD_replicate_append_left a u r s (by omega),
              getD_replicate a φ s hs])
        rw [List.length_replicate, ← hdec] at he'
        have hcell : evol x t (j + 1) = r'.testBit 0 := by
          rw [he'.2 0 (by omega)]; congr 1; omega
        rw [hcell]
        have hfφ := List.all_eq_true.mp hpref φ (List.mem_range.mpr h1)
        dsimp only at hfφ
        cases hc0 : fcolConst0 K (fapplyWord K (List.replicate φ a) S0)
        · rw [hc0, Bool.false_or] at hfφ
          rw [fcolConst1_spec hfφ he'.1 hS', haf]; rfl
        · rw [fcolConst0_spec hc0 he'.1 hS', haf]; rfl
    · simp only [h1, ↓reduceIte]
      by_cases h2 : φ < r
      · simp only [h2, ↓reduceIte]
        have hcenter : w.getD φ false = a := getD_replicate_append_left a u r φ h2
        rw [hcenter]
        by_cases ha : a = true
        · rw [ha, Bool.true_or, Bool.true_or]
        · obtain ⟨hTtailClosed, _, hTtailForce⟩ := frunPhasesForced_of_ne_true hrunForce ha
          have haf : a = false := Bool.eq_false_iff.mpr ha
          obtain ⟨r', he', hS'⟩ := encAt_fiterAtLeast (n0 := r0 - 1) (n := φ) (by omega)
            hTtailClosed he hS (fun s hs => by
              rw [hblock (k + m) s (by omega), getD_replicate_append_left a u r s (by omega)])
          rw [← hdec] at he'
          have hcell : evol x t (j + 1) = r'.testBit 0 := by
            rw [he'.2 0 (by omega)]; congr 1; omega
          rw [hcell]
          cases hc0 : fcolConst0 K Ttail
          · rw [hc0, Bool.false_or] at hTtailForce
            rw [fcolConst1_spec hTtailForce he'.1 hS', haf]; rfl
          · rw [fcolConst0_spec hc0 he'.1 hS', haf]; rfl
      · simp only [h2, ↓reduceIte]
        let ψ := φ - r
        have hψ : ψ < u.length := by omega
        have hφeq : φ = r + ψ := by omega
        have hcenter : w.getD φ false = u.getD ψ false := by
          rw [hφeq]; exact getD_replicate_append_right a u r ψ
        rw [hcenter]
        obtain ⟨r1, he1, hT1⟩ := encAt_fiterAtLeast hr hT0closed he hS (fun s hs => by
          rw [hblock (k + m) s (by omega), getD_replicate_append_left a u r s hs])
        obtain ⟨r', he', hS'⟩ := encAt_fapplyWord (u.take ψ) _ r1 T0 he1 hT1 (fun s hs => by
          rw [List.length_take] at hs
          have hs' : s < ψ := by omega
          have hb := hblock (k + m) (r + s) (by omega)
          rw [show T + (k + m) * (r + u.length) + (r + s) =
            T + (k + m) * (r + u.length) + r + s by omega,
            getD_replicate_append_right a u r s] at hb
          rw [hb, getD_take u ψ s hs'])
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hψ),
          show T + (k + m) * (r + u.length) + r + ψ = t by omega] at he'
        have hcell : evol x t (j + 1) = r'.testBit 0 := by
          rw [he'.2 0 (by omega)]; congr 1; omega
        have hfψ := List.all_eq_true.mp huForce ψ (List.mem_range.mpr hψ)
        dsimp only at hfψ
        cases huψ : u.getD ψ false
        · rw [huψ, Bool.false_or] at hfψ
          simp only [Bool.false_or]
          rw [hcell]
          cases hc0 : fcolConst0 K (fapplyWord K (u.take ψ) T0)
          · rw [hc0, Bool.false_or] at hfψ
            rw [fcolConst1_spec hfψ he'.1 hS']; rfl
          · rw [fcolConst0_spec hc0 he'.1 hS']; rfl
        · rfl
  refine Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero j ⟨T, w.length, hwpos, hcper⟩
    ⟨T + k * w.length, w.length, hwpos, fun t ht => ?_⟩
  show orCol x j (t + w.length) = orCol x j t
  rw [hform t ht, hform (t + w.length) (by omega),
    show t + w.length - T = (t - T) + w.length by omega, Nat.add_mod_right]

/-! ## Part 2: Lifting `Rule30White17Runs` (`W(17)`) to Every Left-Finite Configuration -/

section LeftFiniteWhite17

open Rule30RankedWords Rule30White17Data Rule30White17Runs

abbrev codeAt (x : Int → Bool) (j : Int) (K t : Nat) : Nat := encRowAt x t j K

theorem encAt_unique {x : Int → Bool} {K t : Nat} {j : Int} {a b : Nat}
    (ha : EncAt x K t j a) (hb : EncAt x K t j b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < K
  · rw [ha.2 i hi, hb.2 i hi]
  · have hp : 2 ^ K ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha.1 hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb.1 hp)]

def ReadsAt (x : Int → Bool) (j : Int) (t : Nat) (w : List Bool) : Prop :=
  ∀ i, i < w.length → evol x (t + i) j = w.getD i false

theorem codeAt_word {x : Int → Bool} {j : Int} {K t A : Nat} {w : List Bool}
    (h : ReadsAt x j t w) (hs : A.testBit (codeAt x j K t) = true) :
    (applyWord K w A).testBit (codeAt x j K (t + w.length)) = true := by
  obtain ⟨r, he, hm⟩ := encAt_applyWord w t (codeAt x j K t) A (encAt_encRowAt x K t j) hs h
  rw [encAt_unique he (encAt_encRowAt x K (t + w.length) j)] at hm
  exact hm

theorem readsAt_left {x : Int → Bool} {j : Int} {t : Nat} {u v : List Bool}
    (h : ReadsAt x j t (u ++ v)) : ReadsAt x j t u := by
  intro i hi
  have hh := h i (by simp only [List.length_append]; omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_append, hi] using hh

theorem readsAt_right {x : Int → Bool} {j : Int} {t : Nat} {u v : List Bool}
    (h : ReadsAt x j t (u ++ v)) : ReadsAt x j (t + u.length) v := by
  intro i hi
  have hh := h (u.length + i) (by simp only [List.length_append]; omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_append, Nat.add_assoc,
    show ¬ u.length + i < u.length by omega] using hh

theorem readsAt_take {x : Int → Bool} {j : Int} {t : Nat} {w : List Bool}
    (h : ReadsAt x j t w) (i : Nat) : ReadsAt x j t (w.take i) := by
  intro k hk
  have hk' : k < w.length := by simp only [List.length_take] at hk; omega
  have hh := h k hk'
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take,
    show k < i by simp only [List.length_take] at hk; omega] using hh

def RankedAt (x : Int → Bool) (j : Int) (K E : Nat) (rk : Nat → Nat)
    (w : List Bool) (g : Nat → Nat → Bool) : Prop :=
  ∀ t, ReadsAt x j t w → E.testBit (codeAt x j K t) = true →
    E.testBit (codeAt x j K (t + w.length)) = true ∧
    rk (codeAt x j K (t + w.length)) ≤ rk (codeAt x j K t) ∧
    (rk (codeAt x j K (t + w.length)) = rk (codeAt x j K t) →
      ∀ i, i < w.length → orCol x j (t + i) = g (rk (codeAt x j K t)) i)

theorem rankedAt_nil (x : Int → Bool) (j : Int) (K E : Nat) (rk : Nat → Nat)
    (g : Nat → Nat → Bool) : RankedAt x j K E rk [] g :=
  fun _ _ hs => ⟨hs, Nat.le_refl _, fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩

theorem rankedAt_append {x : Int → Bool} {j : Int} {K E : Nat} {rk : Nat → Nat}
    {u v : List Bool} {g h : Nat → Nat → Bool}
    (hu : RankedAt x j K E rk u g) (hv : RankedAt x j K E rk v h) :
    RankedAt x j K E rk (u ++ v) (fun r i => if i < u.length then g r i else h r (i - u.length)) := by
  intro t ht hs
  obtain ⟨hmid, hle1, ho1⟩ := hu t (readsAt_left ht) hs
  obtain ⟨hend, hle2, ho2⟩ := hv (t + u.length) (readsAt_right ht) hmid
  have hend' : t + (u ++ v).length = (t + u.length) + v.length := by simp [Nat.add_assoc]
  rw [hend']
  refine ⟨hend, Nat.le_trans hle2 hle1, fun he i hi => ?_⟩
  have eq1 : rk (codeAt x j K (t + u.length)) = rk (codeAt x j K t) := by omega
  have eq2 : rk (codeAt x j K ((t + u.length) + v.length)) = rk (codeAt x j K (t + u.length)) := by omega
  by_cases hil : i < u.length
  · simpa [hil] using ho1 eq1 i hil
  · have hir : i - u.length < v.length := by simp only [List.length_append] at hi; omega
    have hh := ho2 eq2 (i - u.length) hir
    rw [eq1] at hh
    simpa [hil, show t + u.length + (i - u.length) = t + i by omega] using hh

theorem no_word_rankedAt {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (K E k : Nat) (rk : Nat → Nat) (w : List Bool) (g : Nat → Nat → Bool)
    (hw : 0 < w.length) (warm : Sub (iterW K w k (fullSet K)) E)
    (hr : RankedAt x j K E rk w g) : ¬ EventuallyWordAt x j w := by
  rintro ⟨T, hT⟩
  have hb : ∀ m, ReadsAt x j (T + m * w.length) w := by
    intro m i hi
    rw [hT _ (by omega), show T + m * w.length + i - T = i + m * w.length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hcper : ∀ t, T ≤ t → evol x (t + w.length) j = evol x t j := by
    intro t ht
    rw [hT t ht, hT (t + w.length) (by omega), show t + w.length - T = (t - T) + w.length by omega,
      Nat.add_mod_right]
  have hfull : (fullSet K).testBit (codeAt x j K T) = true := by
    simp only [fullSet, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (encAt_encRowAt x K T j).1
  obtain ⟨s, he, hm⟩ := encAt_iterW w k T _ _ (encAt_encRowAt x K T j) hfull (fun m i _ hi => hb m i hi)
  have heq := encAt_unique he (encAt_encRowAt x K (T + k * w.length) j)
  have hstart : E.testBit (codeAt x j K (T + k * w.length)) = true := by simpa [heq] using warm s hm
  have hinv : ∀ n, k ≤ n → E.testBit (codeAt x j K (T + n * w.length)) = true := by
    intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    induction d with
    | zero => simpa using hstart
    | succ d ih =>
      have h := (hr _ (hb (k + d)) (ih (by omega))).1
      simpa [Nat.add_mul, Nat.mul_add, Nat.add_assoc] using h
  let R : Nat → Nat := fun n => rk (codeAt x j K (T + n * w.length))
  have hmono : ∀ n, k ≤ n → R (n + 1) ≤ R n := by
    intro n hn
    have h := (hr _ (hb n) (hinv n hn)).2.1
    simpa [R, Nat.add_mul, Nat.add_assoc] using h
  obtain ⟨N, _, hconst⟩ := antitone_eventually_const R k hmono
  have hform : ∀ t, T + N * w.length ≤ t → orCol x j t = g (R N) ((t - T) % w.length) := by
    intro t ht
    have hn : N ≤ (t - T) / w.length := (Nat.le_div_iff_mul_le hw).2 (by omega)
    have hp : (t - T) % w.length < w.length := Nat.mod_lt _ hw
    have hd : T + ((t - T) / w.length) * w.length + (t - T) % w.length = t := by
      have := Nat.div_add_mod (t - T) w.length
      rw [Nat.mul_comm] at this; omega
    have eqr : rk (codeAt x j K ((T + ((t - T) / w.length) * w.length) + w.length)) =
        rk (codeAt x j K (T + ((t - T) / w.length) * w.length)) := by
      have h1 := hconst ((t - T) / w.length + 1) (by omega)
      have h0 := hconst ((t - T) / w.length) hn
      simpa [R, Nat.add_mul, Nat.add_assoc] using h1.trans h0.symm
    have hh := (hr _ (hb ((t - T) / w.length)) (hinv _ (by omega))).2.2 eqr _ hp
    rw [hd] at hh
    change orCol x j t = g (R ((t - T) / w.length)) ((t - T) % w.length) at hh
    rw [hconst _ hn] at hh
    exact hh
  apply Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero j ⟨T, w.length, hw, hcper⟩
  refine ⟨T + N * w.length, w.length, hw, fun t ht => ?_⟩
  show orCol x j (t + w.length) = orCol x j t
  rw [hform t ht, hform (t + w.length) (by omega),
    show t + w.length - T = (t - T) + w.length by omega, Nat.add_mod_right]

theorem rank_blockAt {x : Int → Bool} {j : Int} (t r q : Nat) (hr : 1 ≤ r) (hq : 17 ≤ q)
    (h : ReadsAt x j t (word r q)) (hs : E.testBit (codeAt x j 14 t) = true) :
    E.testBit (codeAt x j 14 (t + (word r q).length)) = true ∧
    rank (codeAt x j 14 (t + (word r q).length)) ≤ rank (codeAt x j 14 t) ∧
    (rank (codeAt x j 14 (t + (word r q).length)) = rank (codeAt x j 14 t) →
      rank (codeAt x j 14 t) = 0 ∨ (rank (codeAt x j 14 t) = 4 ∧ r = 3) ∨
      (rank (codeAt x j 14 t) = 8 ∧ r = 3)) := by
  have hslt : codeAt x j 14 t < 2 ^ 14 := (encAt_encRowAt x 14 t j).1
  obtain ⟨_, hregion⟩ := partition (codeAt x j 14 t) hslt hs
  have hendlt : codeAt x j 14 (t + (word r q).length) < 2 ^ 14 :=
    (encAt_encRowAt x 14 (t + (word r q).length) j).1
  have cases : rank (codeAt x j 14 t) = 0 ∨ rank (codeAt x j 14 t) = 1 ∨ rank (codeAt x j 14 t) = 2 ∨
    rank (codeAt x j 14 t) = 3 ∨ rank (codeAt x j 14 t) = 4 ∨ rank (codeAt x j 14 t) = 5 ∨
    rank (codeAt x j 14 t) = 6 ∨ rank (codeAt x j 14 t) = 7 ∨ rank (codeAt x j 14 t) = 8 := by omega
  rcases cases with hj | hj | hj | hj | hj | hj | hj | hj | hj
  · rw [hj] at hregion ⊢
    have hh := target0 _ hendlt (advance0 r q hr hq _ (codeAt_word h hregion))
    exact ⟨hh.1, hh.2, fun _ => Or.inl rfl⟩
  · rw [hj] at hregion ⊢
    have hh := target1 _ hendlt (advance1 r q hr hq _ (codeAt_word h hregion))
    exact ⟨hh.1, by omega, fun he => by omega⟩
  · rw [hj] at hregion ⊢
    have hh := target2 _ hendlt (advance2 r q hr hq _ (codeAt_word h hregion))
    exact ⟨hh.1, by omega, fun he => by omega⟩
  · rw [hj] at hregion ⊢
    have hh := target3 _ hendlt (advance3 r q hr hq _ (codeAt_word h hregion))
    exact ⟨hh.1, by omega, fun he => by omega⟩
  · rw [hj] at hregion ⊢
    have hm := codeAt_word h hregion
    have hh := target4 _ hendlt (advance4 r q hr hq _ hm)
    refine ⟨hh.1, hh.2, fun he => ?_⟩
    have hr3 : r = 3 := by
      by_cases hn : r = 3
      · exact hn
      exfalso
      have rc : r = 1 ∨ r = 2 ∨ 4 ≤ r := by omega
      rcases rc with rfl | rfl | h4
      · have hx := exitTarget4_1 _ hendlt (exit4_1 q hq _ hm); omega
      · have hx := exitTarget4_2 _ hendlt (exit4_2 q hq _ hm); omega
      · have hx := exitTarget4_4 _ hendlt (exit4_4 r q h4 hq _ hm); omega
    exact Or.inr (Or.inl ⟨rfl, hr3⟩)
  · rw [hj] at hregion ⊢
    have hh := target5 _ hendlt (advance5 r q hr hq _ (codeAt_word h hregion))
    exact ⟨hh.1, by omega, fun he => by omega⟩
  · rw [hj] at hregion ⊢
    have hh := target6 _ hendlt (advance6 r q hr hq _ (codeAt_word h hregion))
    exact ⟨hh.1, by omega, fun he => by omega⟩
  · rw [hj] at hregion ⊢
    have hh := target7 _ hendlt (advance7 r q hr hq _ (codeAt_word h hregion))
    exact ⟨hh.1, by omega, fun he => by omega⟩
  · rw [hj] at hregion ⊢
    have hm := codeAt_word h hregion
    have hh := target8 _ hendlt (advance8 r q hr hq _ hm)
    refine ⟨hh.1, hh.2, fun he => ?_⟩
    have hr3 : r = 3 := by
      by_cases hn : r = 3
      · exact hn
      exfalso
      have rc : r = 1 ∨ r = 2 ∨ 4 ≤ r := by omega
      rcases rc with rfl | rfl | h4
      · have hx := exitTarget8_1 _ hendlt (exit8_1 q hq _ hm); omega
      · have hx := exitTarget8_2 _ hendlt (exit8_2 q hq _ hm); omega
      · have hx := exitTarget8_4 _ hendlt (exit8_4 r q h4 hq _ hm); omega
    exact Or.inr (Or.inr ⟨rfl, hr3⟩)

theorem driver_observationAt {x : Int → Bool} {j : Int} (t r q rk_val : Nat)
    (h : ReadsAt x j t (word r q))
    (hs : (region rk_val).testBit (codeAt x j 14 t) = true)
    (hp : ∀ i, Const 14 (applyWord 14 (List.replicate i false)
      (applyWord 14 (List.replicate r true) (region rk_val))) (decide (delayAt rk_val r ≤ i))) :
    ∀ i, i < (word r q).length → orCol x j (t + i) = response (r, q) rk_val i := by
  intro i hi
  have hc := h i hi
  rw [word_getD] at hc
  unfold orCol response
  rw [hc]
  by_cases hir : i < r
  · simp [hir]
  · have htake : (word r q).take i = List.replicate r true ++ List.replicate (i - r) false := by
      have hi' : i - r ≤ q := by simp only [word, List.length_append, List.length_replicate] at hi; omega
      simp [word, List.take_append, List.take_replicate,
        Nat.min_eq_right (by omega : r ≤ i), Nat.min_eq_left hi']
    have hm := codeAt_word (readsAt_take h i) hs
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), htake, apply_append] at hm
    have hh := hp (i - r) (codeAt x j 14 (t + i)) (encAt_encRowAt x 14 (t + i) j).1 hm
    have hb := (encAt_encRowAt x 14 (t + i) j).2 0 (by decide)
    have hb' : (codeAt x j 14 (t + i)).testBit 0 = evol x (t + i) (j + 1) := by
      simpa using hb
    simpa [hir, ← hb'] using hh

theorem rankedAt_driver (x : Int → Bool) (j : Int) (a : Nat × Nat) (ha : Good a) :
    RankedAt x j 14 E rank (driver a) (response a) := by
  intro t ht hs
  obtain ⟨he, hle, hallow⟩ := rank_blockAt t a.1 a.2 ha.1 ha.2 ht hs
  refine ⟨he, hle, fun heq => ?_⟩
  have hreg := (partition _ (encAt_encRowAt x 14 t j).1 hs).2
  apply driver_observationAt t a.1 a.2 (rank (codeAt x j 14 t)) ht hreg
  intro i
  rcases hallow heq with h0 | ⟨h4, hr⟩ | ⟨h8, hr⟩
  · simpa [h0, region, delayAt] using profile a.1 ha.1 i
  · simpa [h4, hr, region, delayAt] using exception4 i
  · simpa [h8, hr, region, delayAt] using exception8 i

theorem rankedAt_blocks (x : Int → Bool) (j : Int) (as : List (Nat × Nat))
    (ha : ∀ a ∈ as, Good a) :
    RankedAt x j 14 E rank (blocks as) (outputs as) := by
  induction as with
  | nil => exact rankedAt_nil x j 14 E rank _
  | cons a as ih =>
    exact rankedAt_append (rankedAt_driver x j a (ha a List.mem_cons_self))
      (ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)))

/-- Left-finite lift of `W(17)` (`not_eventually_long_white_runs_leftmost`):
for every nonempty block list `as` with `1 ≤ a.1 ∧ 17 ≤ a.2` for all `a ∈ as`, no column `j` of
any configuration `x` with a leftmost black cell eventually repeats
`1^(r₁) 0^(q₁) ⋯ 1^(rₘ) 0^(qₘ)`, whatever the transient. -/
theorem not_eventually_long_white_runs_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (as : List (Nat × Nat)) (hne : as ≠ []) (ha : ∀ a ∈ as, 1 ≤ a.1 ∧ 17 ≤ a.2) :
    ¬ EventuallyWordAt x j (as.flatMap (fun a => List.replicate a.1 true ++ List.replicate a.2 false)) := by
  change ¬ EventuallyWordAt x j (blocks as)
  have hw : 0 < (blocks as).length := by
    cases as with
    | nil => exact (hne rfl).elim
    | cons a as =>
      have h := (ha a List.mem_cons_self).1
      change 0 < (driver a ++ blocks as).length
      simp only [List.length_append, word, List.length_replicate]
      omega
  exact no_word_rankedAt hlo hzero j 14 E 2 rank (blocks as) (outputs as) hw
    (blocks_warm as hne ha) (rankedAt_blocks x j as ha)

theorem not_eventually_long_white_runs_finite {x : Int → Bool}
    (hfin : FinConfig x) (hne_cfg : ∃ p, x p = true) (j : Int)
    (as : List (Nat × Nat)) (hne : as ≠ []) (ha : ∀ a ∈ as, 1 ≤ a.1 ∧ 17 ≤ a.2) :
    ¬ EventuallyWordAt x j (as.flatMap (fun a => List.replicate a.1 true ++ List.replicate a.2 false)) := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne_cfg
  exact not_eventually_long_white_runs_leftmost hlo hzero j as hne ha

/-- All pure-black tails `1^k` (`k ≥ 1`) after `q ≥ 17` white cells are excluded on every
left-finite configuration. -/
theorem not_eventually_black_white_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (k q : Nat) (hk : 1 ≤ k) (hq : 17 ≤ q) :
    ¬ EventuallyWordAt x j (List.replicate q false ++ List.replicate k true) := by
  intro hw
  have hw' : Rule30FiniteStrips.EventuallyWord x j
      (List.replicate q false ++ List.replicate k true) := hw
  have hrot : EventuallyWordAt x j (List.replicate k true ++ List.replicate q false) :=
    Rule30WordRotation.eventuallyWord_swap (by simp; omega) hw'
  have h1 := not_eventually_long_white_runs_leftmost hlo hzero j [(k, q)] (by simp)
    (fun a ha => by simp at ha; subst ha; exact ⟨hk, hq⟩)
  exact h1 (by simpa using hrot)

end LeftFiniteWhite17

/-! ## Part 3: Kernel-Checked Strip Certificates for Three-to-Six-Bit Cores (widths `6` to `12`) -/

-- Length 3
theorem cert_101 : fparamStripCert false 9 [true, false, true] 10 3 = true := by decide +kernel

-- Length 4
theorem cert_1001 : fparamStripCert false 17 [true, false, false, true] 8 3 = true := by decide +kernel
theorem cert_1101 : fparamStripCert false 9 [true, true, false, true] 12 4 = true := by decide +kernel

-- Length 5 (`10101` uses `Rule30WhitePadding10101`)
theorem cert_10011 : fparamStripCert false 8 [true, false, false, true, true] 9 4 = true := by decide +kernel
theorem cert_10111 : fparamStripCert false 9 [true, false, true, true, true] 8 3 = true := by decide +kernel
theorem cert_11001 : fparamStripCert false 18 [true, true, false, false, true] 10 2 = true := by decide +kernel
theorem cert_11011 : fparamStripCert false 9 [true, true, false, true, true] 6 2 = true := by decide +kernel

-- Length 6 (the other six-cell cores use the certificates in `Rule30Certificates.Padded*`)
theorem cert_100001 : fparamStripCert false 17 [true, false, false, false, false, true] 11 3 = true := by decide +kernel
theorem cert_100101 : fparamStripCert false 16 [true, false, false, true, false, true] 8 3 = true := by decide +kernel
theorem cert_101001 : fparamStripCert false 9 [true, false, true, false, false, true] 8 4 = true := by decide +kernel
theorem cert_101111 : fparamStripCert false 9 [true, false, true, true, true, true] 6 2 = true := by decide +kernel
theorem cert_110011 : fparamStripCert false 8 [true, true, false, false, true, true] 9 2 = true := by decide +kernel

/-! ## Part 4: Classic Single-Seed Helpers & Short-Tail `r ≥ 17` Exclusions -/

/-- An eventual word of the single seed's center column may start at any of its cells. -/
theorem eventuallyWord_swap {u v : List Bool} (hpos : 0 < (u ++ v).length)
    (h : EventuallyWord (u ++ v)) : EventuallyWord (v ++ u) := by
  have h' : Rule30FiniteStrips.EventuallyWord Rule30Realization.seed 0 (u ++ v) := by
    simpa only [Rule30FiniteStrips.EventuallyWord, EventuallyWord, Rule30Realization.evol_seed]
      using h
  simpa only [Rule30FiniteStrips.EventuallyWord, EventuallyWord, Rule30Realization.evol_seed] using
    Rule30WordRotation.eventuallyWord_swap hpos h'

/-- `0^q 1` is the white end `1 0^q`, read from its white run. -/
theorem not_eventuallyWord_zeros_one (q : Nat) (hq : 9 ≤ q) :
    ¬ EventuallyWord (List.replicate q false ++ [true]) := fun h =>
  Rule30WhiteEndNine.not_eventually_white_end_ge9 q hq (eventuallyWord_swap (by simp) h)

/-- `0^r 1 1` as an eventual word: its white run and its two black cells, with period `r + 2`. -/
theorem not_eventuallyWord_zeros_11 (r : Nat) (hr : 8 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ [true, true]) := by
  rintro ⟨T, hT⟩
  have hlen : (List.replicate r false ++ [true, true]).length = r + 2 := by simp
  have at_ : ∀ i, i < r + 2 →
      Rule30Prize.center (T + i) = (List.replicate r false ++ [true, true]).getD i false := by
    intro i hi
    have := hT (T + i) (by omega)
    rw [hlen, show T + i - T = i by omega, Nat.mod_eq_of_lt hi] at this
    exact this
  refine Rule30WhiteRunEight.no_white_run_11_ge8 T r T hr (fun t ht => ?_) (Nat.le_refl T)
    (fun i hi => ?_) ?_ ?_
  · show Rule30Jen.cell (t + (r + 2)) 0 = Rule30Jen.cell t 0
    rw [hT _ (by omega), hT t ht, hlen, show t + (r + 2) - T = (t - T) + (r + 2) by omega,
      Nat.add_mod_right]
  · rw [at_ i (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    simp [hi]
  · rw [at_ r (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  · rw [show T + r + 1 = T + (r + 1) by omega, at_ (r + 1) (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp

/-- All pure black tails of length at least three, including lengths beyond the six-cell API. -/
theorem no_padded_word_black (k : Nat) (hk : 3 ≤ k) (q : Nat) (hq : 17 ≤ q) :
    ¬ EventuallyWord (List.replicate q false ++ List.replicate k true) := by
  intro h
  exact Rule30White17Runs.not_eventually_black_white k q (by omega) hq
    (eventuallyWord_swap (by simp; omega) h)

/-- `0^q 1111` is not an eventual word of the centre column for `q ≥ 7`. -/
theorem not_eventuallyWord_zeros_1111 (q : Nat) (hq : 7 ≤ q) :
    ¬ EventuallyWord (List.replicate q false ++ [true, true, true, true]) :=
  Rule30Certificates.PaddedStratifiedShort.not_eventually_0q_1111_ge7_center q hq

private theorem lift_fparam_seed {u : List Bool} {r0 K k r : Nat}
    (hK : 1 ≤ K) (hr0 : 1 ≤ r0) (hcert : fparamStripCert false r0 u K k = true) (hr : r0 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ u) := by
  have hlo : seed 0 = true := by decide
  have hzero : ∀ p : Int, p < 0 → seed p = false := fun p hp => by simp [seed, show p ≠ 0 by omega]
  intro hew
  have hew' : EventuallyWordAt seed 0 (List.replicate r false ++ u) := by
    simpa only [EventuallyWordAt, EventuallyWord, evol_seed] using hew
  exact not_eventually_fparam_word_leftmost hlo hzero 0 false r0 u K k hK hr0 hcert r hr hew'

/-- The mixed-word deadline gives the single-seed bound already at seven zeros. -/
theorem not_eventuallyWord_zeros_1011 (r : Nat) (hr : 7 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ [true, false, true, true]) := by
  have hlo : seed 0 = true := by decide
  have hz : ∀ p : Int, p < 0 → seed p = false := fun p hp => by simp [seed, show p ≠ 0 by omega]
  intro h
  apply Rule30Mixed1011.no_single hlo hz 0 r hr
  exact (Rule30FiniteStrips.eventuallyWord_periodic_and_seed_iff seed 0 _).2.mpr h

/-- `0^r 1101` as an eventual word: excluded for all `r ≥ 11` (and indeed `r ≥ 9`). -/
theorem not_eventuallyWord_zeros_1101 (r : Nat) (hr : 11 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ [true, true, false, true]) :=
  lift_fparam_seed (by decide) (by decide) cert_1101 (by omega)

/-- `0^r 10011` as an eventual word: excluded for all `r ≥ 9` (and indeed `r ≥ 8`). -/
theorem not_eventuallyWord_zeros_10011 (r : Nat) (hr : 9 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ [true, false, false, true, true]) :=
  lift_fparam_seed (by decide) (by decide) cert_10011 (by omega)

/-- `0^r 11011` as an eventual word: excluded for all `r ≥ 9` by parametric strip certificates. -/
theorem not_eventuallyWord_zeros_11011 (r : Nat) (hr : 9 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ [true, true, false, true, true]) :=
  lift_fparam_seed (by decide) (by decide) cert_11011 hr

/-- `0^r 101111` as an eventual word: excluded for all `r ≥ 9` by parametric strip certificates. -/
theorem not_eventuallyWord_zeros_101111 (r : Nat) (hr : 9 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ [true, false, true, true, true, true]) :=
  lift_fparam_seed (by decide) (by decide) cert_101111 hr

private theorem replicate_append_false (a b : Nat) :
    List.replicate a false ++ List.replicate b false = List.replicate (a + b) false := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, Nat.succ_add, ih]

private theorem replicate_getD (r n : Nat) : (List.replicate r false).getD n false = false := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => simp [List.replicate_succ]
    | succ n => simpa only [List.replicate_succ, List.getD_cons_succ] using ih n

/-- An all-white word cannot be an eventual center pattern, including the empty word. -/
theorem not_eventuallyWord_all_white (u : List Bool)
    (hu : ∀ b, b ∈ u → b = false) : ¬ EventuallyWord u := by
  rintro ⟨T, hT⟩
  apply Rule30Prize.no_column_eventually_constant 0
  refine ⟨T, false, fun t ht => ?_⟩
  rw [hT t ht, List.eq_replicate_of_mem hu]
  exact replicate_getD _ _

/-- Every core in `shortCores` is excluded after `r ≥ 17` white cells on every left-finite configuration. -/
theorem no_short_core_leftFinite_17 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (i : Int) (v : List Bool) (hv : v ∈ shortCores) (r : Nat) (hr : 17 ≤ r) :
    ¬ Rule30FiniteStrips.EventuallyWord x i (List.replicate r false ++ v) := by
  simp only [shortCores, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_eventually_black_white_leftmost hlo hzero i 1 r (by decide) hr
  · exact not_eventually_black_white_leftmost hlo hzero i 2 r (by decide) hr
  · exact not_eventually_fparam_word_leftmost hlo hzero i false 9 [true, false, true] 10 3
      (by decide) (by decide) cert_101 r (by omega)
  · exact not_eventually_black_white_leftmost hlo hzero i 3 r (by decide) hr
  · exact not_eventually_fparam_word_leftmost hlo hzero i false 17 [true, false, false, true] 8 3
      (by decide) (by decide) cert_1001 r hr
  · exact Rule30Mixed1011.no_single hlo hzero i r (by omega)
  · exact not_eventually_fparam_word_leftmost hlo hzero i false 9 [true, true, false, true] 12 4
      (by decide) (by decide) cert_1101 r (by omega)
  · exact not_eventually_black_white_leftmost hlo hzero i 4 r (by decide) hr

/-- Universal short-tail exclusion (`no_short_tail_leftFinite_17`):
lowers the `r ≥ 49` bound of `Rule30ShortTail.no_short_tail_leftFinite` to `r ≥ 17` for all
tails `u` of length `u.length ≤ 4`, in every column `i : Int` of every configuration `x` with a
leftmost black cell, whatever the transient. -/
theorem no_short_tail_leftFinite_17 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (i : Int) (u : List Bool) (hu : u.length ≤ 4) (r : Nat) (hr : 17 ≤ r) :
    ¬ Rule30FiniteStrips.EventuallyWord x i (List.replicate r false ++ u) := by
  intro hword
  rcases short_decomposition u hu with hz | ⟨a, b, v, hv, he⟩
  · obtain ⟨T, hT⟩ := hword
    apply Rule30FiniteConfigs.no_column_eventually_constant hlo hzero i
    refine ⟨T, false, fun t ht => ?_⟩
    rw [hT t ht]
    have hzword : ∀ bit, bit ∈ List.replicate r false ++ u → bit = false := by
      intro bit hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (List.mem_replicate.mp hb).2
      · exact hz bit hb
    rw [List.eq_replicate_of_mem hzword]
    exact replicate_getD _ _
  · rw [he] at hword
    have hword' : Rule30FiniteStrips.EventuallyWord x i
        ((List.replicate r false ++ List.replicate a false ++ v) ++ List.replicate b false) := by
      simpa only [List.append_assoc] using hword
    have hrot := Rule30WordRotation.eventuallyWord_swap (by simp; omega) hword'
    have hlist : List.replicate b false ++ (List.replicate r false ++ List.replicate a false ++ v) =
        List.replicate (b + (r + a)) false ++ v := by
      rw [replicate_append_false, ← List.append_assoc, replicate_append_false]
    rw [hlist] at hrot
    exact no_short_core_leftFinite_17 hlo hzero i v hv (b + (r + a)) (by omega) hrot

/-- Short-tail exclusion for nonzero finite configurations (`no_short_tail_finite_17`). -/
theorem no_short_tail_finite_17 {x : Int → Bool}
    (hfin : FinConfig x) (hne : ∃ p, x p = true)
    (i : Int) (u : List Bool) (hu : u.length ≤ 4) (r : Nat) (hr : 17 ≤ r) :
    ¬ Rule30FiniteStrips.EventuallyWord x i (List.replicate r false ++ u) := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne
  exact no_short_tail_leftFinite_17 hlo hzero i u hu r hr

/-- Short-tail exclusion on the single-seed center column (`no_padded_word_len_le_4_ge_17`). -/
theorem no_padded_word_len_le_4_ge_17 (u : List Bool) (hu : u.length ≤ 4) (r : Nat) (hr : 17 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ u) := by
  have hzero : ∀ p : Int, p < 0 → seed p = false := by
    intro p hp; simp [seed, show p ≠ 0 by omega]
  have h := no_short_tail_leftFinite_17 (x := seed) (lo := 0) (by decide) hzero 0 u hu r hr
  simpa only [Rule30FiniteStrips.EventuallyWord, EventuallyWord, evol_seed] using h

/-- Alias for `no_padded_word_len_le_4_ge_17`. -/
theorem no_short_tail_seed_17 (u : List Bool) (hu : u.length ≤ 4) (r : Nat) (hr : 17 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ u) :=
  no_padded_word_len_le_4_ge_17 u hu r hr

/-- A column with period `P` from tick `T` on and `r ≤ P` white ticks from tick `a ≥ T` on repeats `0^r u`, where `u` has the other
`P - r` readings. -/
theorem eventuallyWord_of_period {x : Int → Bool} (i : Int) {T P a r : Nat}
    (hP : 0 < P) (hper : ∀ t, T ≤ t → evol x (t + P) i = evol x t i) (ha : T ≤ a) (hrP : r ≤ P)
    (hwhite : ∀ s, s < r → evol x (a + s) i = false) :
    Rule30FiniteStrips.EventuallyWord x i
      (List.replicate r false ++ (List.range (P - r)).map fun j => evol x (a + r + j) i) := by
  let u := (List.range (P - r)).map (fun j => evol x (a + r + j) i)
  have hlen : (List.replicate r false ++ u).length = P := by simp [u]; omega
  refine ⟨a, fun t ht => ?_⟩
  rw [hlen]
  let q := (t - a) % P
  have hq : q < P := Nat.mod_lt _ hP
  have hevol : evol x t i = evol x (a + q) i := by
    have hh := Rule30Jen.periodic_mul (f := fun t => evol x t i) (T := T) (P := P)
      hper ((t - a) / P) (a + q) (by omega)
    have heq : a + q + (t - a) / P * P = t := by
      have hd := Nat.div_add_mod (t - a) P
      dsimp [q]; rw [Nat.mul_comm] at hd; omega
    rw [heq] at hh; exact hh
  rw [hevol]
  change evol x (a + q) i = (List.replicate r false ++ u).getD q false
  simp only [List.getD_eq_getElem?_getD]
  by_cases hqr : q < r
  · rw [List.getElem?_append_left (l₁ := List.replicate r false) (l₂ := u) (by simpa using hqr),
      List.getElem?_replicate_of_lt hqr]
    exact hwhite q hqr
  · have hqu : q - r < P - r := by omega
    rw [List.getElem?_append_right (l₁ := List.replicate r false) (l₂ := u) (by simp; omega),
      List.length_replicate]
    change evol x (a + q) i =
      (((List.range (P - r)).map (fun j => evol x (a + r + j) i))[q - r]?).getD false
    rw [List.getElem?_map, List.getElem?_range hqu]
    simp only [Option.map_some, Option.getD_some]
    congr 1; omega

/-- Periodic short-complement exclusion (`no_period_with_short_complement_17`):
no eventual period `P > 0` in any column `i` of any left-finite configuration can contain `r ≥ 17`
consecutive white cells with `P - r ≤ 4` remaining phases. -/
theorem no_period_with_short_complement_17 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) {T P a r : Nat}
    (hP : 0 < P) (hper : ∀ t, T ≤ t → evol x (t + P) i = evol x t i)
    (ha : T ≤ a) (hr : 17 ≤ r) (hrP : r ≤ P) (hcomp : P - r ≤ 4)
    (hwhite : ∀ s, s < r → evol x (a + s) i = false) : False := by
  exact no_short_tail_leftFinite_17 hlo hzero i _ (by simpa using hcomp) r hr
    (eventuallyWord_of_period i hP hper ha hrP hwhite)

/-- Periodic short-complement exclusion for `Rule30Prize.center` (`r ≥ 17`, `P - r ≤ 4`). -/
theorem no_center_period_with_short_complement_17 {T P a r : Nat}
    (hP : 0 < P) (hper : ∀ t, T ≤ t → Rule30Prize.center (t + P) = Rule30Prize.center t)
    (ha : T ≤ a) (hr : 17 ≤ r) (hrP : r ≤ P) (hcomp : P - r ≤ 4)
    (hwhite : ∀ s, s < r → Rule30Prize.center (a + s) = false) : False := by
  have hlo : seed 0 = true := by decide
  have hzero : ∀ p : Int, p < 0 → seed p = false := fun p hp => by simp [seed, show p ≠ 0 by omega]
  refine no_period_with_short_complement_17 hlo hzero 0 hP (fun t ht => ?_) ha hr hrP hcomp (fun s hs => ?_)
  · rw [evol_seed, evol_seed]; exact hper t ht
  · rw [evol_seed]; exact hwhite s hs

/-! ## Part 4b: Stratified and Cyclic White-Padded Tightening (`1^7`, `110111`, `1101001`, `1011011`) -/

private def closeWhite13 : Nat → Nat → Nat
  | 0, S => S
  | n + 1, S =>
    let next := S ||| Rule30StratifiedStripCertificates.fimage 13 false S
    if next == S then S else closeWhite13 n next

private def envelope13 (S : Nat) : Nat :=
  closeWhite13 64 (Rule30StratifiedStripCertificates.fIterN 13 false 16 S)

private def blackRun7 : List Bool := List.replicate 7 true

private def afterBlack7 (E : Nat) : Nat :=
  Rule30StratifiedStripCertificates.fApplyWord 13 blackRun7 E

private def sbFirst : Nat := envelope13 (fullSet 13)
private def sbSecond : Nat := envelope13 (afterBlack7 sbFirst)
private def sbThird : Nat := envelope13 (afterBlack7 sbSecond)
private def sbStable : Nat := envelope13 (afterBlack7 sbThird)

private def cert_0r_1111111_ge16 : Rule30StratifiedStripCertificates.FParamCert where
  a := false
  r0 := 16
  u := blackRun7
  K := 13
  warmups := [sbFirst, sbSecond, sbThird]
  wInv := sbStable

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem cert_0r_1111111_ge16_ok : cert_0r_1111111_ge16.check = true := by
  decide +kernel

/-- For every column of any configuration with a leftmost black cell, `0^r 1^7` (`r ≥ 16`)
cannot occur as an eventual periodic tail, lowering the bound for `1^7` from `17` to `16`. -/
theorem not_eventually_zeros_seven_black_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (r : Nat) (hr : 16 ≤ r) :
    ¬ Rule30StratifiedStripCertificates.EventuallyWordAt x j
        (List.replicate r false ++ List.replicate 7 true) :=
  Rule30StratifiedStripCertificates.not_eventually_fParam_leftmost hlo hzero j
    cert_0r_1111111_ge16 cert_0r_1111111_ge16_ok r hr

theorem not_eventually_zeros_seven_black_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 16 ≤ r) :
    ¬ Rule30StratifiedStripCertificates.EventuallyWordAt x j
        (List.replicate r false ++ List.replicate 7 true) :=
  Rule30StratifiedStripCertificates.not_eventually_fParam_finite hfin hne j
    cert_0r_1111111_ge16 cert_0r_1111111_ge16_ok r hr

theorem not_eventually_zeros_seven_black (r : Nat) (hr : 16 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ List.replicate 7 true) :=
  Rule30StratifiedStripCertificates.not_eventually_fParam
    cert_0r_1111111_ge16 cert_0r_1111111_ge16_ok r hr

private def rankCert_0000000001101001_d2 : Rule30StratifiedStripCertificates.StratifiedCert :=
  { w := [false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true],
    K := 11,
    k := 3,
    levels := [
      (true, 0x4000000040000000000000000000000040000000000000000000000040000000400000000000000040000000400000000000000000000000000000004000000000000000000000000000000000000000400000000000000000000000400000004000000000000000400000004000000040000000000000000000000040000000400000004000000000000000400000004000000000000000000000000000000000000000000000004000000040000000400000000000000000000000400000000000000000000000000000000000000040000000000000000000000040000000400000000000000040000000400000004000),
      (false, 0x100000000000000010000000000000000000000000400000001000000000000010000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000004000000010000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000040000000100000004000001000000000100000000000000000000000000000000000001000000000000000000000000000000000000000044000000000000000400000001000000400000000000000045000000000000004000000000000),
      (true, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
      (false, 0x4000000000000000400000000000000000000000000000040000000000000000000000000000000000000000000000044000000000000004000000000000000440000000000000000000000000000000000000000000000440000000000000000000000000000004000000000000000400000000000000040000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
      (true, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    ] }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rankCert_0000000001101001_d2_ok : rankCert_0000000001101001_d2.check = true := by
  decide +kernel

private def cert_0r_1101001_ge10 : Rule30StratifiedStripCertificates.FParamStratifiedCert :=
  { a := false, r0 := 10, u := [true, true, false, true, false, false, true], K := 10, warmups := [0x28683028a120202820290022a120222b282820292020002220290062a02822230060302a802020292009002221200222282820212020102220280062a028222128683028a120202820290022a120222b282820292020002220290062a02822230060302a802020292009002221200222282820212020102220280062a0282221, 0x2028202020202028202800222020202a2028202020200020202800222020202200202022002020282008002220200022202820202020002020280022202020202028202020202028202800222020202a202820202020002020280022202020220020202200202028200800222020002220282020202000202028002220202020, 0x2020202020202020202000202020202020202020202000202020002020202020002020200020202020000020202000202020202020200020202000202020202020202020202020202020002020202020202020202020002020200020202020200020202000202020200000202020002020202020202000202020002020202020], levels := [(true, 0x400000000000000040000000400000004000000040000000400000004000000040000000000000004000000040000000400000004000000040000000400000004000000000000000400000004000000040000000400000004000000040000000400000000000000040000000400000004000000040000000400000004000, 0x20000000200000002000000020000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000200000000000000020000000200000002000000020000000200000000000000020000000000000002000000020000000200000), (false, 0x4000000104010000000004010000040040000001000100004000040100010000000004000101000040000001000104004100000100010000400004010001000040000001040100000000040100000400400000010001000040000401000100000000040001010000400000010001040041000001000100004000040100010, 0x2020000000202000202000000020202020200000002000000020000000202020002000000020200020000000002000202020000000200000002000000020202020200000002020002020000000202020202000000020000000200000002020200020000000202000200000000020002020200000002000000020000000202020), (true, 0x1000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000010000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000, 0x2020200000202020202000200020202020202000002000200020002000202020002020000020200020000020002000202020200000200020002000200020202020202000002020202020002000202020202020000020002000200020002020200020200000202000200000200020002020202000002000200020002000202020), (false, 0x400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000004000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000, 0x2020200000202020202000200020202020202020002000002020002000202020002020000020202020000020002000202020202000200000002000200020202020202000002020202020002000202020202020200020000020200020002020200020200000202020200000200020002020202020002000000020002000202020), (true, 0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000, 0x2020202020202020202000202020202020202020202000202020002020202020002020200020202020000020202000202020202020200020202000202020202020202020202020202020002020202020202020202020002020200020202020200020202000202020200000202020002020202020202000202020002020202020)] }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cert_0r_1101001_ge10_ok : cert_0r_1101001_ge10.check = true := by
  decide +kernel

/-- Infinite family `0^r 1101001` (`r ≥ 9`) excluded across every column of every leftmost-black
configuration, lowering the seven-cell tail bound from
`Rule30ArbitraryWhitePadding.paddingThreshold 7` to `9` via a `d = 2` cyclic stratified certificate
at `r = 9` and a parametric stratified certificate for `r ≥ 10`. -/
theorem not_eventually_zeros_1101001_ge9_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (r : Nat) (hr : 9 ≤ r) :
    ¬ Rule30StratifiedStripCertificates.EventuallyWordAt x j
        (List.replicate r false ++ [true, true, false, true, false, false, true]) := by
  by_cases h9 : r = 9
  · subst h9
    exact Rule30StratifiedStripCertificates.not_eventually_double_leftmost hlo hzero j
      [false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true]
      (by decide) rankCert_0000000001101001_d2 rfl rankCert_0000000001101001_d2_ok
  · exact Rule30StratifiedStripCertificates.not_eventually_fParamStratified_leftmost hlo hzero j
      cert_0r_1101001_ge10 cert_0r_1101001_ge10_ok r (show 10 ≤ r by omega)

theorem not_eventually_zeros_1101001_ge9_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 9 ≤ r) :
    ¬ Rule30StratifiedStripCertificates.EventuallyWordAt x j
        (List.replicate r false ++ [true, true, false, true, false, false, true]) := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne
  exact not_eventually_zeros_1101001_ge9_leftmost hlo hzero j r hr

theorem not_eventually_zeros_1101001_ge9 (r : Nat) (hr : 9 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ [true, true, false, true, false, false, true]) := by
  intro hew
  have hlo : seed0 0 = true := rfl
  have hzero : ∀ p, p < 0 → seed0 p = false := fun p hp => by
    unfold seed0; simp [show p ≠ 0 by omega]
  exact not_eventually_zeros_1101001_ge9_leftmost hlo hzero 0 r hr
    ((Rule30StratifiedStripCertificates.eventuallyWordAt_seed0_iff _).2 hew)

private def rankCert_000000000110111 : Rule30StratifiedStripCertificates.StratifiedCert :=
  { w := [false, false, false, false, false, false, false, false, false, true, true, false, true, true, true],
    K := 9,
    k := 2,
    levels := [
      (true, 0x4400444040000404440000044040440044004404000000044400404440004004400004404000440044004004004000004400400400000004040040444000400),
      (false, 0x110000000000000001000000010000001100000000000000010000000100000010000000000000000100000001000000110000500010001001000000010),
      (false, 0x400000000000400000001000000000005000100010000000000000001000000010000000000000000000100000000000000000000000000000000),
      (false, 0x10000000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
      (true, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    ] }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rankCert_000000000110111_ok : rankCert_000000000110111.check = true := by
  decide +kernel

private def cert_0r_110111_ge10 : Rule30StratifiedStripCertificates.FParamCert :=
  { a := false, r0 := 10, u := [true, true, false, true, true, true], K := 10, warmups := [0x20683028a120202820290022a020222a282820292020002220290022002820230060202a8020202920080022202002222828202120201022202800622028202120281020a120202820280022a0202029002020290020002220290022202802220060202a80202029200800222120022228282020202010222020006220282021, 0x20202028202020202020002020202020202820282020002220280022002020200020202a0020202020080020202000202028202020200022202800222020202020280020202020202020002220202020002020280020002220280020202000200020202a00202020200800202020002020282020202000222020002220202020, 0x2020202820202020202000202020202020282028202000202028002000202020002020280020202020080020202000202028202000200020202800202020202020280020202020202020002020202020002020280020002020280020202000200020202800202020200800202020002020282020002000202020002020202020], wInv := 0x2020202020202020202000202020202020202020202000202020002000202020002020200020202020000020202000202020202000200020202000202020202020200020202020202020002020202020002020200020002020200020202000200020202000202020200000202020002020202020002000202020002020202020 }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cert_0r_110111_ge10_ok : cert_0r_110111_ge10.check = true := by
  decide +kernel

/-- Infinite family `0^r 110111` (`r ≥ 9`) excluded across every column of every leftmost-black
configuration, lowering the six-bit core bound for `110111` from `10` to `9`. -/
theorem not_eventually_zeros_110111_ge9_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (r : Nat) (hr : 9 ≤ r) :
    ¬ Rule30StratifiedStripCertificates.EventuallyWordAt x j
        (List.replicate r false ++ [true, true, false, true, true, true]) := by
  by_cases h9 : r = 9
  · subst h9
    exact Rule30StratifiedStripCertificates.not_eventually_stratified_leftmost hlo hzero j
      rankCert_000000000110111 rankCert_000000000110111_ok
  · exact Rule30StratifiedStripCertificates.not_eventually_fParam_leftmost hlo hzero j
      cert_0r_110111_ge10 cert_0r_110111_ge10_ok r (show 10 ≤ r by omega)

theorem not_eventually_zeros_110111_ge9_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 9 ≤ r) :
    ¬ Rule30StratifiedStripCertificates.EventuallyWordAt x j
        (List.replicate r false ++ [true, true, false, true, true, true]) := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne
  exact not_eventually_zeros_110111_ge9_leftmost hlo hzero j r hr

theorem not_eventually_zeros_110111_ge9 (r : Nat) (hr : 9 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ [true, true, false, true, true, true]) := by
  intro hew
  have hlo : seed0 0 = true := rfl
  have hzero : ∀ p, p < 0 → seed0 p = false := fun p hp => by
    unfold seed0; simp [show p ≠ 0 by omega]
  exact not_eventually_zeros_110111_ge9_leftmost hlo hzero 0 r hr
    ((Rule30StratifiedStripCertificates.eventuallyWordAt_seed0_iff _).2 hew)

private def rankCert_00000001011011 : Rule30StratifiedStripCertificates.StratifiedCert :=
  { w := [false, false, false, false, false, false, false, true, false, true, true, false, true, true],
    K := 7,
    k := 3,
    levels := [
      (true, 0x2000a0002080a080800020002080a080),
      (false, 0x2800000020000000280000002010100),
      (true, 0x80000000000000008000000000),
      (false, 0x1010100000100000101000000000000),
      (true, 0x1000000000000000000)
    ] }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem rankCert_00000001011011_ok : rankCert_00000001011011.check = true := by
  decide +kernel

private def cert_0r_1011011_ge8 : Rule30StratifiedStripCertificates.FParamStratifiedCert :=
  { a := false, r0 := 8, u := [true, false, true, true, false, true, true], K := 8, warmups := [0xa868b26ba120322b28299262a128222ba868b26ba120322b28299262a128222b, 0xa028a22aa020222a20288222a020222aa028a22aa020222a20288222a020222a, 0x2028202a2020202a202800222020202a2028202a2020202a202800222020202a, 0x2028202820202028202800202020202820282028202020282028002020202028], levels := [(true, 0x2000a0002080a080800020002080a0802000a0002080a080800020002080a080, 0x2020202000202020202000200020202020202020002020202020002000202020)] }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cert_0r_1011011_ge8_ok : cert_0r_1011011_ge8.check = true := by
  decide +kernel

/-- Infinite family `0^r 1011011` (`r ≥ 7`) excluded across every column of every leftmost-black
configuration, lowering the seven-cell tail bound from
`Rule30ArbitraryWhitePadding.paddingThreshold 7` to `7` via a stratified certificate at `r = 7`
and a parametric stratified certificate for `r ≥ 8`. -/
theorem not_eventually_zeros_1011011_ge7_leftmost {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (r : Nat) (hr : 7 ≤ r) :
    ¬ Rule30StratifiedStripCertificates.EventuallyWordAt x j
        (List.replicate r false ++ [true, false, true, true, false, true, true]) := by
  by_cases h7 : r = 7
  · subst h7
    exact Rule30StratifiedStripCertificates.not_eventually_stratified_leftmost hlo hzero j
      rankCert_00000001011011 rankCert_00000001011011_ok
  · exact Rule30StratifiedStripCertificates.not_eventually_fParamStratified_leftmost hlo hzero j
      cert_0r_1011011_ge8 cert_0r_1011011_ge8_ok r (show 8 ≤ r by omega)

theorem not_eventually_zeros_1011011_ge7_finite {x : Int → Bool} (hfin : FinConfig x)
    (hne : ∃ p, x p = true) (j : Int) (r : Nat) (hr : 7 ≤ r) :
    ¬ Rule30StratifiedStripCertificates.EventuallyWordAt x j
        (List.replicate r false ++ [true, false, true, true, false, true, true]) := by
  obtain ⟨lo, hlo, hzero⟩ := exists_leftmost hfin hne
  exact not_eventually_zeros_1011011_ge7_leftmost hlo hzero j r hr

theorem not_eventually_zeros_1011011_ge7 (r : Nat) (hr : 7 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ [true, false, true, true, false, true, true]) := by
  intro hew
  have hlo : seed0 0 = true := rfl
  have hzero : ∀ p, p < 0 → seed0 p = false := fun p hp => by
    unfold seed0; simp [show p ≠ 0 by omega]
  exact not_eventually_zeros_1011011_ge7_leftmost hlo hzero 0 r hr
    ((Rule30StratifiedStripCertificates.eventuallyWordAt_seed0_iff _).2 hew)

/-! ## Lower bounds from strip trees

`Rule30StripTrees` settles a word on strips of up to 47 cells. Where a white tick of the certificate
may repeat, one check excludes every list of blocks `0^r u`, and the white runs of the blocks may
differ. The other certificates settle single words below the bounds above. None of the bounds is
shown to be least. -/

/-- Every repeating list of blocks `0^r 10101` with `r ≥ 24` is excluded, in every column of every
left-finite configuration. The white runs of the blocks may differ. -/
theorem excluded_blocks_10101 (rs : List Nat) (hne : rs ≠ []) (hrs : ∀ r, r ∈ rs → 24 ≤ r) :
    Rule30StripTrees.Excluded (Rule30StripTrees.blocks
      [true, false, true, false, true] rs) :=
  Rule30StripTrees.excluded_blocks (h := 6) _ (by decide)
    (fun p hp => Rule30StripTrees.tick_of_ticks Rule30Certificates.PaddedTreesLong.ticks24_10101 p
      (Nat.zero_le _) (by rw [Nat.zero_add]; exact hp))
    Rule30Certificates.PaddedTreesLong.loop24_10101 rs hne hrs

/-- `0^r 10101` for `r ≥ 24`. -/
theorem excluded_10101 (r : Nat) (hr : 24 ≤ r) : Rule30StripTrees.Excluded
    (List.replicate r false ++ [true, false, true, false, true]) := by
  simpa [Rule30StripTrees.blocks, Rule30StripTrees.padded] using
    excluded_blocks_10101 [r] (by simp) (by simpa using hr)

/-- Every repeating list of blocks `0^r 10001` with `r ≥ 9` is excluded, in every column of every
left-finite configuration. The white runs of the blocks may differ. -/
theorem excluded_blocks_10001 (rs : List Nat) (hne : rs ≠ []) (hrs : ∀ r, r ∈ rs → 9 ≤ r) :
    Rule30StripTrees.Excluded (Rule30StripTrees.blocks
      [true, false, false, false, true] rs) :=
  Rule30StripTrees.excluded_blocks (h := 5) _ (by decide)
    (fun p hp => Rule30StripTrees.tick_of_ticks Rule30Certificates.PaddedTreesLong.ticks9_10001 p
      (Nat.zero_le _) (by rw [Nat.zero_add]; exact hp))
    Rule30Certificates.PaddedTreesLong.loop9_10001 rs hne hrs

/-- `0^r 10001` for `r ≥ 9`. -/
theorem excluded_10001 (r : Nat) (hr : 9 ≤ r) : Rule30StripTrees.Excluded
    (List.replicate r false ++ [true, false, false, false, true]) := by
  simpa [Rule30StripTrees.blocks, Rule30StripTrees.padded] using
    excluded_blocks_10001 [r] (by simp) (by simpa using hr)

/-- Every repeating list of blocks `0^r 11011001` with `r ≥ 9` is excluded, in every column of every
left-finite configuration. The white runs of the blocks may differ. -/
theorem excluded_blocks_11011001 (rs : List Nat) (hne : rs ≠ []) (hrs : ∀ r, r ∈ rs → 9 ≤ r) :
    Rule30StripTrees.Excluded (Rule30StripTrees.blocks
      [true, true, false, true, true, false, false, true] rs) :=
  Rule30StripTrees.excluded_blocks (h := 6) _ (by decide)
    (fun p hp => Rule30StripTrees.tick_of_ticks Rule30Certificates.PaddedTreesLong.ticks9_11011001 p
      (Nat.zero_le _) (by rw [Nat.zero_add]; exact hp))
    Rule30Certificates.PaddedTreesLong.loop9_11011001 rs hne hrs

/-- `0^r 11011001` for `r ≥ 8`. -/
theorem excluded_11011001 (r : Nat) (hr : 8 ≤ r) : Rule30StripTrees.Excluded
    (List.replicate r false ++ [true, true, false, true, true, false, false, true]) := by
  by_cases h : 9 ≤ r
  · simpa [Rule30StripTrees.blocks, Rule30StripTrees.padded] using
      excluded_blocks_11011001 [r] (by simp) (by simpa using h)
  · obtain rfl : r = 8 := by omega
    exact Rule30Certificates.PaddedTreesCopies.excluded8_11011001

/-- Every repeating list of blocks `0^r 101111111001` with `r ≥ 5` is excluded, in every column of every
left-finite configuration. The white runs of the blocks may differ. -/
theorem excluded_blocks_101111111001 (rs : List Nat) (hne : rs ≠ []) (hrs : ∀ r, r ∈ rs → 5 ≤ r) :
    Rule30StripTrees.Excluded (Rule30StripTrees.blocks
      [true, false, true, true, true, true, true, true, true, false, false, true] rs) :=
  Rule30StripTrees.excluded_blocks (h := 2) _ (by decide)
    (fun p hp => Rule30StripTrees.tick_of_ticks Rule30Certificates.PaddedTreesLong.ticks5_101111111001 p
      (Nat.zero_le _) (by rw [Nat.zero_add]; exact hp))
    Rule30Certificates.PaddedTreesLong.loop5_101111111001 rs hne hrs

/-- `0^r 101111111001` for `r ≥ 2`. -/
theorem excluded_101111111001 (r : Nat) (hr : 2 ≤ r) : Rule30StripTrees.Excluded
    (List.replicate r false ++ [true, false, true, true, true, true, true, true, true, false, false, true]) := by
  by_cases h : 5 ≤ r
  · simpa [Rule30StripTrees.blocks, Rule30StripTrees.padded] using
      excluded_blocks_101111111001 [r] (by simp) (by simpa using h)
  · obtain rfl | rfl | rfl : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    · exact Rule30Certificates.PaddedTreesCopies.excluded2_101111111001
    · exact Rule30Certificates.PaddedTreesCopies.excluded3_101111111001
    · exact Rule30Certificates.PaddedTreesCopies.excluded4_101111111001

/-- Every repeating list of blocks `0^r 101111111011` with `r ≥ 5` is excluded, in every column of every
left-finite configuration. The white runs of the blocks may differ. -/
theorem excluded_blocks_101111111011 (rs : List Nat) (hne : rs ≠ []) (hrs : ∀ r, r ∈ rs → 5 ≤ r) :
    Rule30StripTrees.Excluded (Rule30StripTrees.blocks
      [true, false, true, true, true, true, true, true, true, false, true, true] rs) :=
  Rule30StripTrees.excluded_blocks (h := 2) _ (by decide)
    (fun p hp => Rule30StripTrees.tick_of_ticks Rule30Certificates.PaddedTreesLong.ticks5_101111111011 p
      (Nat.zero_le _) (by rw [Nat.zero_add]; exact hp))
    Rule30Certificates.PaddedTreesLong.loop5_101111111011 rs hne hrs

/-- `0^r 101111111011` for `r ≥ 3`. -/
theorem excluded_101111111011 (r : Nat) (hr : 3 ≤ r) : Rule30StripTrees.Excluded
    (List.replicate r false ++ [true, false, true, true, true, true, true, true, true, false, true, true]) := by
  by_cases h : 5 ≤ r
  · simpa [Rule30StripTrees.blocks, Rule30StripTrees.padded] using
      excluded_blocks_101111111011 [r] (by simp) (by simpa using h)
  · obtain rfl | rfl : r = 3 ∨ r = 4 := by omega
    · exact Rule30Certificates.PaddedTreesCopies.excluded3_101111111011
    · exact Rule30Certificates.PaddedTreesCopies.excluded4_101111111011

/-- `0^r 111` for `r ≥ 15`. -/
theorem excluded_111 (r : Nat) (hr : 15 ≤ r) : Rule30StripTrees.Excluded30
    (List.replicate r false ++ [true, true, true]) := by
  by_cases h : 17 ≤ r
  · exact fun _ _ hlo hzero i =>
      no_short_tail_leftFinite_17 hlo hzero i _ (by decide) r h
  · have h : r = 15 ∨ r = 16 := by omega
    rcases h with rfl | rfl
    · exact Rule30Certificates.PaddedTreesShort.excluded15_111.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded16_111.rule30

/-- `0^r 1001` for `r ≥ 16`. -/
theorem excluded_1001 (r : Nat) (hr : 16 ≤ r) : Rule30StripTrees.Excluded30
    (List.replicate r false ++ [true, false, false, true]) := by
  by_cases h : 17 ≤ r
  · exact fun _ _ hlo hzero i =>
      no_short_tail_leftFinite_17 hlo hzero i _ (by decide) r h
  · obtain rfl : r = 16 := by omega
    exact Rule30Certificates.PaddedTreesShort.excluded16_1001.rule30

/-- `0^r 101011` for `r ≥ 7`. -/
theorem excluded_101011 (r : Nat) (hr : 7 ≤ r) : Rule30StripTrees.Excluded30
    (List.replicate r false ++ [true, false, true, false, true, true]) := by
  by_cases h : 8 ≤ r
  · exact fun _ _ hlo hzero i =>
      Rule30Certificates.PaddedStratifiedSix.not_eventually_0q_101011_ge8 hlo hzero i r h
  · obtain rfl : r = 7 := by omega
    exact Rule30Certificates.PaddedTreesShort.excluded7_101011.rule30

/-- `0^r 101101` for `r ≥ 11`. -/
theorem excluded_101101 (r : Nat) (hr : 11 ≤ r) : Rule30StripTrees.Excluded30
    (List.replicate r false ++ [true, false, true, true, false, true]) := by
  by_cases h : 15 ≤ r
  · exact fun _ _ hlo hzero i =>
      Rule30Certificates.PaddedStratifiedSix.not_eventually_0q_101101_ge15 hlo hzero i r h
  · have h : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact Rule30Certificates.PaddedTreesShort.excluded11_101101.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded12_101101.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded13_101101.rule30
    · exact Rule30Certificates.PaddedTrees101101.excluded14_101101.rule30

/-- `0^r 110001` for `r ≥ 10`. -/
theorem excluded_110001 (r : Nat) (hr : 10 ≤ r) : Rule30StripTrees.Excluded30
    (List.replicate r false ++ [true, true, false, false, false, true]) := by
  by_cases h : 14 ≤ r
  · exact fun _ _ hlo hzero i =>
      Rule30Certificates.PaddedLayered110001.not_eventually_0q_110001_ge14 hlo hzero i r h
  · have h : r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact Rule30Certificates.Padded110001Ten.excluded10_110001.rule30
    · exact Rule30Certificates.Padded110001Clock.excluded11_110001.rule30
    · exact Rule30Certificates.Padded110001Clock.excluded12_110001.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded13_110001.rule30

/-- `0^r 111011` for `r ≥ 9`. -/
theorem excluded_111011 (r : Nat) (hr : 9 ≤ r) : Rule30StripTrees.Excluded30
    (List.replicate r false ++ [true, true, true, false, true, true]) := by
  by_cases h : 15 ≤ r
  · exact fun _ _ hlo hzero i =>
      Rule30Certificates.PaddedLayeredB.not_eventually_0q_111011_ge15 hlo hzero i r h
  · have h : r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Rule30Certificates.PaddedTreesShort.excluded9_111011.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded10_111011.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded11_111011.rule30
    · exact Rule30Certificates.PaddedTrees111011.excluded12_111011.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded13_111011.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded14_111011.rule30

/-- `0^r 111101` for `r ≥ 20`. -/
theorem excluded_111101 (r : Nat) (hr : 20 ≤ r) : Rule30StripTrees.Excluded30
    (List.replicate r false ++ [true, true, true, true, false, true]) := by
  by_cases h : 22 ≤ r
  · exact fun _ _ hlo hzero i =>
      Rule30Certificates.PaddedLayeredA.not_eventually_0q_111101_ge22 hlo hzero i r h
  · have h : r = 20 ∨ r = 21 := by omega
    rcases h with rfl | rfl
    · exact Rule30Certificates.PaddedTreesShort.excluded20_111101.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded21_111101.rule30

/-- `0^r 1011011` for `r ≥ 6`. -/
theorem excluded_1011011 (r : Nat) (hr : 6 ≤ r) : Rule30StripTrees.Excluded30
    (List.replicate r false ++ [true, false, true, true, false, true, true]) := by
  by_cases h : 7 ≤ r
  · exact fun _ _ hlo hzero i =>
      not_eventually_zeros_1011011_ge7_leftmost hlo hzero i r h
  · obtain rfl : r = 6 := by omega
    exact Rule30Certificates.PaddedTreesShort.excluded6_1011011.rule30

/-- `0^r 1101001` for `r ≥ 6`. -/
theorem excluded_1101001 (r : Nat) (hr : 6 ≤ r) : Rule30StripTrees.Excluded30
    (List.replicate r false ++ [true, true, false, true, false, false, true]) := by
  by_cases h : 9 ≤ r
  · exact fun _ _ hlo hzero i =>
      not_eventually_zeros_1101001_ge9_leftmost hlo hzero i r h
  · have h : r = 6 ∨ r = 7 ∨ r = 8 := by omega
    rcases h with rfl | rfl | rfl
    · exact Rule30Certificates.PaddedTrees1101001.excluded6_1101001.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded7_1101001.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded8_1101001.rule30

/-- `0^r 1111111` for `r ≥ 12`. -/
theorem excluded_1111111 (r : Nat) (hr : 12 ≤ r) : Rule30StripTrees.Excluded30
    (List.replicate r false ++ [true, true, true, true, true, true, true]) := by
  by_cases h : 16 ≤ r
  · exact fun _ _ hlo hzero i =>
      not_eventually_zeros_seven_black_leftmost hlo hzero i r h
  · have h : r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact Rule30Certificates.PaddedTreesShort.excluded12_1111111.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded13_1111111.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded14_1111111.rule30
    · exact Rule30Certificates.PaddedTreesShort.excluded15_1111111.rule30

/-! ## Tails of seven and eight cells

Most of the 96 black-ended tails of seven or eight cells need no stored data: `fparamStripCert` computes the
strip sets in the kernel from the tail, the white run, the strip width and the number of periods before
the sets are stable. The other tails have strip trees. -/

/-- The cells of a tail, written as a binary number that starts with a black cell. -/
def ofDigits (m : Nat) : List Bool := (List.range (m.log2 + 1)).reverse.map m.testBit

/-- The check for a tail, a least white run, a strip width and a number of periods. -/
def rowOK (q : Nat × Nat × Nat × Nat) : Bool :=
  decide (1 ≤ q.2.1) && decide (1 ≤ q.2.2.1) &&
    fparamStripCert false q.2.1 (ofDigits q.1) q.2.2.1 q.2.2.2

def rowsA : List (Nat × Nat × Nat × Nat) := [
  (0b1000001, 16, 12, 4), (0b1000011, 8, 9, 3), (0b1000101, 17, 8, 2), (0b1001001, 18, 8, 2),
  (0b1001011, 16, 8, 3), (0b1001101, 17, 8, 3), (0b1001111, 10, 10, 2), (0b1010011, 9, 6, 2),
  (0b1010101, 11, 13, 3)]

def rowsB : List (Nat × Nat × Nat × Nat) := [
  (0b1010111, 16, 8, 3), (0b1011001, 17, 9, 3)]

def rowsC : List (Nat × Nat × Nat × Nat) := [
  (0b1100011, 15, 8, 2), (0b1100101, 14, 9, 3), (0b1100111, 17, 12, 4), (0b1101011, 9, 12, 3),
  (0b1101101, 18, 10, 2), (0b1101111, 9, 7, 2), (0b1110001, 18, 12, 2), (0b1110011, 19, 10, 4)]

def rowsD : List (Nat × Nat × Nat × Nat) := [
  (0b1110101, 17, 8, 3), (0b1110111, 15, 8, 3), (0b1111001, 16, 8, 3), (0b1111011, 8, 6, 2),
  (0b1111101, 17, 12, 3), (0b10000001, 18, 10, 2), (0b10000011, 13, 8, 3),
  (0b10000101, 16, 10, 3), (0b10001001, 17, 8, 2), (0b10001011, 16, 8, 3),
  (0b10001101, 18, 10, 2), (0b10001111, 16, 9, 2), (0b10010001, 18, 9, 2),
  (0b10010011, 13, 11, 3), (0b10010101, 18, 10, 2), (0b10010111, 16, 8, 3),
  (0b10011001, 23, 10, 3), (0b10011011, 16, 8, 2), (0b10100001, 17, 12, 3), (0b10100011, 8, 7, 3)]

def rowsE : List (Nat × Nat × Nat × Nat) := [
  (0b10100111, 9, 9, 4), (0b10101001, 16, 9, 3), (0b10101011, 16, 11, 3), (0b10101111, 16, 9, 3),
  (0b10110011, 14, 9, 3), (0b10110101, 16, 8, 2), (0b10111001, 9, 9, 3), (0b10111011, 8, 9, 4),
  (0b10111101, 25, 10, 2), (0b10111111, 9, 8, 2), (0b11000001, 17, 10, 3), (0b11000011, 8, 9, 3),
  (0b11000101, 16, 11, 3), (0b11000111, 17, 11, 3)]

def rowsF : List (Nat × Nat × Nat × Nat) := [
  (0b11001001, 16, 8, 4), (0b11001011, 18, 8, 2), (0b11001101, 18, 10, 2), (0b11001111, 13, 9, 4),
  (0b11010011, 15, 8, 3), (0b11010101, 15, 11, 3), (0b11010111, 17, 9, 3), (0b11011011, 8, 8, 3),
  (0b11011101, 17, 11, 4), (0b11100011, 15, 8, 3), (0b11100101, 18, 10, 2),
  (0b11100111, 16, 8, 3), (0b11101001, 18, 10, 2), (0b11101011, 16, 8, 3),
  (0b11101101, 16, 11, 3), (0b11110011, 13, 9, 4), (0b11110101, 14, 11, 4),
  (0b11110111, 18, 8, 2), (0b11111001, 15, 9, 4), (0b11111011, 16, 8, 2), (0b11111101, 24, 10, 3),
  (0b11111111, 16, 8, 2)]

/-- Tail, least white run, strip width and number of periods, in 6 parts to save memory. -/
def eightRows : List (Nat × Nat × Nat × Nat) :=
  rowsA ++ rowsB ++ rowsC ++ rowsD ++ rowsE ++ rowsF

private theorem rowsA_check : rowsA.all rowOK = true := by decide +kernel
private theorem rowsB_check : rowsB.all rowOK = true := by decide +kernel
private theorem rowsC_check : rowsC.all rowOK = true := by decide +kernel
private theorem rowsD_check : rowsD.all rowOK = true := by decide +kernel
private theorem rowsE_check : rowsE.all rowOK = true := by decide +kernel
private theorem rowsF_check : rowsF.all rowOK = true := by decide +kernel

theorem eightRows_check : eightRows.all rowOK = true := by
  simp only [eightRows, List.all_append, rowsA_check, rowsB_check, rowsC_check, rowsD_check, rowsE_check, rowsF_check, Bool.and_self]

/-- The tails with strip trees in which a white tick may repeat, with their bounds. -/
def treeTails : List (List Bool × Nat) := [
  ([true, false, true, false, false, false, true], 16),
  ([true, false, true, true, true, true, true], 9),
  ([true, true, false, false, false, false, true], 33),
  ([true, false, false, false, false, true, true, true], 20),
  ([true, false, false, true, true, true, false, true], 15),
  ([true, false, false, true, true, true, true, true], 16),
  ([true, false, true, true, false, false, false, true], 16),
  ([true, true, false, true, true, true, true, true], 9),
  ([true, true, true, false, false, false, false, true], 24),
  ([true, true, true, false, true, true, true, true], 21),
  ([true, true, true, true, false, false, false, true], 21),
  ([true, false, false, false, true, true, true], 24),
  ([true, false, true, true, true, false, true], 16),
  ([true, false, true, false, false, true, false, true], 22),
  ([true, false, true, false, true, true, false, true], 20),
  ([true, false, true, true, false, true, true, true], 30),
  ([true, true, false, true, false, false, false, true], 17)]

/-- Each tail in `treeTails` is excluded from its bound on, also if the white runs differ from block to block. -/
theorem excluded_blocks_trees (q : List Bool × Nat) (hq : q ∈ treeTails) (rs : List Nat) (hne : rs ≠ [])
    (hrs : ∀ r, r ∈ rs → q.2 ≤ r) : Rule30StripTrees.Excluded (Rule30StripTrees.blocks q.1 rs) := by
  simp only [treeTails, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Rule30Certificates.PaddedTreesEight.blocks16_1010001 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEight.blocks9_1011111 rs hne hrs
  · exact Rule30Certificates.PaddedTrees1100001.blocks33_1100001 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEight.blocks20_10000111 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEight.blocks15_10011101 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEight.blocks16_10011111 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEight.blocks16_10110001 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEight.blocks9_11011111 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEight.blocks24_11100001 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEightEarly.blocks21_11101111 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEight.blocks21_11110001 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEightEarly.blocks24_1000111 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEightEarly.blocks16_1011101 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEightEarly.blocks22_10100101 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEightEarly.blocks20_10101101 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEightEarly.blocks30_10110111 rs hne hrs
  · exact Rule30Certificates.PaddedTreesEightEarly.blocks17_11010001 rs hne hrs

/-- The tails of seven and eight cells that are not in `eightRows`, with their bounds. -/
def eightTrees : List (List Bool × Nat) := treeTails ++ [
  ([true, true, true, true, true, true, true], 12),
  ([true, true, false, true, false, false, true], 6),
  ([true, false, true, true, false, true, true], 6),
  ([true, true, false, true, true, false, false, true], 8)]

/-- All black-ended tails of seven and eight cells with their bounds. -/
def eightBounds : List (List Bool × Nat) :=
  eightRows.map (fun q => (ofDigits q.1, q.2.1)) ++ eightTrees

private theorem excluded30_of_blocks {u : List Bool} {R : Nat}
    (h : ∀ rs : List Nat, rs ≠ [] → (∀ r, r ∈ rs → R ≤ r) →
      Rule30StripTrees.Excluded (Rule30StripTrees.blocks u rs)) (r : Nat) (hr : R ≤ r) :
    Rule30StripTrees.Excluded30 (List.replicate r false ++ u) := by
  have := h [r] (by simp) (by simpa using hr)
  simp only [Rule30StripTrees.blocks, Rule30StripTrees.padded, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at this
  exact this.rule30

/-- **Tails of seven and eight cells in every column.** Each black-ended tail is excluded from its bound
in `eightBounds` on, in every column of every row with a leftmost black cell. -/
theorem excluded_eight (q : List Bool × Nat) (hq : q ∈ eightBounds) (r : Nat) (hr : q.2 ≤ r) :
    Rule30StripTrees.Excluded30 (List.replicate r false ++ q.1) := by
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have h := List.all_eq_true.mp eightRows_check p hp
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact fun _ _ hlo hzero i =>
      not_eventually_fparam_word_leftmost hlo hzero i false p.2.1 _ _ _ h.1.2 h.1.1 h.2 r hr
  · rcases List.mem_append.mp hq with hq | hq
    · exact excluded30_of_blocks (excluded_blocks_trees q hq) r hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact excluded_1111111 r hr
      · exact excluded_1101001 r hr
      · exact excluded_1011011 r hr
      · exact (excluded_11011001 r hr).rule30

/-- The bound of a tail in `eightBounds`. -/
def eightBound (v : List Bool) : Nat :=
  ((eightBounds.find? (fun q => q.1 == v)).map (·.2)).getD 74

/-! ## Part 5: Unified `paddedBound` for All Tails `u : List Bool` -/

/-- White-padding bound for black-ended cores of at most eight cells (`eightBound` for seven and eight). -/
def sharpenedCoreBound (v : List Bool) : Nat :=
  if v = [true, true, true, true] then 7
  else if v = [true, true] then 8
  else if v = [true, false, false, true, true] then 8
  else if v = [true, true, false, false, true, true] then 8
  else if v = [true, true, true, false, true] then 8
  else if v = [true, true, true, true, true] then 8
  else if v = [true, false, true, false, true, true] then 7
  else if v = [true] then 9
  else if v = [true, false, true] then 9
  else if v = [true, false, true, true] then 7
  else if v = [true, true, false, true] then 9
  else if v = [true, false, true, true, true] then 9
  else if v = [true, true, false, true, true] then 9
  else if v = [true, false, true, false, false, true] then 9
  else if v = [true, false, true, true, true, true] then 9
  else if v = [true, true, false, true, true, true] then 9
  else if v = [true, false, false, false, true] then 9
  else if v = [true, false, false, false, true, true] then 13
  else if v = [true, true, false, false, false, true] then 10
  else if v = [true, true, false, true, false, true] then 14
  else if v = [true, true, true, true, true, true] then 14
  else if v = [true, false, true, true, false, true] then 11
  else if v = [true, true, true, false, false, true] then 15
  else if v = [true, true, true, false, true, true] then 9
  else if v = [true, false, false, true, false, true] then 16
  else if v = [true, true, true] then 15
  else if v = [true, false, false, true] then 16
  else if v = [true, false, false, false, false, true] then 17
  else if v = [true, false, false, true, true, true] then 17
  else if v = [true, true, false, false, true] then 18
  else if v = [true, true, true, true, false, true] then 20
  else if v = [true, false, true, false, true] then 24
  else eightBound v

/-- Strip leading and trailing `false` cells from a Boolean word to recover its black-ended core. -/
def trimFalse (u : List Bool) : List Bool :=
  ((u.dropWhile (! ·)).reverse.dropWhile (! ·)).reverse

/-- A white-padding bound for every tail of `N` cells. It is linear in `N` up to `N = 1000000`: the bounds of
`Rule30MixedWhitePadding` for `N ≤ 300` and the two bounds of `Rule30LinearWhitePadding` after that. Above `1000000` it is
`Rule30BlocksBeforeWhite.enough`. -/
def longTailBound (N : Nat) : Nat :=
  if N ≤ 300 then Rule30MixedWhitePadding.white N
  else if N ≤ 5770 then 44*N+200
  else if N ≤ 1000000 then 12*N+1357269
  else Rule30BlocksBeforeWhite.enough N

/-- The level of a harmless tail in `Rule30EndingsOfEveryLength`: `15` or `118`. -/
def level (u : List Bool) : Nat :=
  if Rule30EndingsOfEveryLength.Safe 15 u then 15 else 118

/-- The bound of `Rule30EndingsOfEveryLength` for a harmless tail. -/
def safeTailBound (u : List Bool) : Nat := 7*((u.length+1)/2)+1+max (level u) (2*((u.length+1)/2)+1)

/-- The smaller of the two bounds if the tail is harmless, and `longTailBound` otherwise. -/
def tailBound (u : List Bool) : Nat :=
  if Rule30EndingsOfEveryLength.Safe 118 u then min (longTailBound u.length) (safeTailBound u) else longTailBound u.length

theorem tailBound_le (u : List Bool) : tailBound u ≤ longTailBound u.length := by
  unfold tailBound; split <;> omega

/-- A white-padding bound for every tail `u : List Bool`:
- tails of at most eight cells use `sharpenedCoreBound` of their black-ended core (`7` if all white);
- `101111011` has `6`, other pure black tails have `17`, and every other tail has
  `tailBound u`: linear in the length, without a limit, if the tail is harmless. -/
def paddedBound (u : List Bool) : Nat :=
  if u.length ≤ 8 then
    if u.all (! ·) then 7
    else sharpenedCoreBound (trimFalse u)
  else if u = [true, false, true, true, true, true, false, true, true] then 6
  else if u = List.replicate u.length true then 17
  else tailBound u

theorem no_sharpened_core_seed (v : List Bool)
    (hv : v ∈ (shortCores ++ fiveCores) ++ sixCores) (r : Nat) (hr : sharpenedCoreBound v ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ v) := by
  simp only [shortCores, fiveCores, sixCores, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at hv
  rcases hv with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_eventuallyWord_zeros_one r (by simpa [sharpenedCoreBound] using hr)
  · exact not_eventuallyWord_zeros_11 r (by simpa [sharpenedCoreBound] using hr)
  · exact lift_fparam_seed (by decide) (by decide) cert_101 (by simpa [sharpenedCoreBound] using hr)
  · exact (excluded_111 r (by simpa [sharpenedCoreBound] using hr)).center
  · exact (excluded_1001 r (by simpa [sharpenedCoreBound] using hr)).center
  · exact not_eventuallyWord_zeros_1011 r (by simpa [sharpenedCoreBound] using hr)
  · exact lift_fparam_seed (by decide) (by decide) cert_1101 (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedStratifiedShort.not_eventually_0q_1111_ge7_center r (by simpa [sharpenedCoreBound] using hr)
  · exact (excluded_10001 r (by simpa [sharpenedCoreBound] using hr)).rule30.center
  · exact lift_fparam_seed (by decide) (by decide) cert_10011 (by simpa [sharpenedCoreBound] using hr)
  · exact (excluded_10101 r (by simpa [sharpenedCoreBound] using hr)).rule30.center
  · exact lift_fparam_seed (by decide) (by decide) cert_10111 (by simpa [sharpenedCoreBound] using hr)
  · exact lift_fparam_seed (by decide) (by decide) cert_11001 (by simpa [sharpenedCoreBound] using hr)
  · exact lift_fparam_seed (by decide) (by decide) cert_11011 (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedStratifiedShort.not_eventually_0q_11101_ge8_center r (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedStratifiedShort.not_eventually_0q_11111_ge8_center r (by simpa [sharpenedCoreBound] using hr)
  · exact lift_fparam_seed (by decide) (by decide) cert_100001 (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedStratifiedSix.not_eventually_0q_100011_ge13_center r (by simpa [sharpenedCoreBound] using hr)
  · exact lift_fparam_seed (by decide) (by decide) cert_100101 (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedLayeredA.not_eventually_0q_100111_ge17_center r (by simpa [sharpenedCoreBound] using hr)
  · exact lift_fparam_seed (by decide) (by decide) cert_101001 (by simpa [sharpenedCoreBound] using hr)
  · exact (excluded_101011 r (by simpa [sharpenedCoreBound] using hr)).center
  · exact (excluded_101101 r (by simpa [sharpenedCoreBound] using hr)).center
  · exact lift_fparam_seed (by decide) (by decide) cert_101111 (by simpa [sharpenedCoreBound] using hr)
  · exact (excluded_110001 r (by simpa [sharpenedCoreBound] using hr)).center
  · exact lift_fparam_seed (by decide) (by decide) cert_110011 (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedLayeredB.not_eventually_0q_110101_ge14_center r (by simpa [sharpenedCoreBound] using hr)
  · exact not_eventually_zeros_110111_ge9 r (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedStratifiedSix.not_eventually_0q_111001_ge15_center r (by simpa [sharpenedCoreBound] using hr)
  · exact (excluded_111011 r (by simpa [sharpenedCoreBound] using hr)).center
  · exact (excluded_111101 r (by simpa [sharpenedCoreBound] using hr)).center
  · exact Rule30Certificates.PaddedStratifiedSix.not_eventually_0q_111111_ge14_center r (by simpa [sharpenedCoreBound] using hr)

private def wordsLe8 : List (List Bool) := (List.range 9).flatMap Rule30Jen.allLists

private theorem mem_wordsLe8 {u : List Bool} (h : u.length ≤ 8) : u ∈ wordsLe8 :=
  List.mem_flatMap.mpr ⟨u.length, List.mem_range.mpr (by omega), Rule30Jen.mem_allLists u⟩

/-- White cells before the first black cell. -/
private def lead (u : List Bool) : Nat := (u.takeWhile (! ·)).length

private theorem trim_core_check : wordsLe8.all (fun u =>
    u.all (! ·) ||
      let v := trimFalse u
      (((shortCores ++ fiveCores) ++ sixCores).contains v ||
          eightBounds.any (fun q => q.1 == v && sharpenedCoreBound v == q.2)) &&
        decide (0 < v.length) &&
        u == List.replicate (lead u) false ++ v ++
          List.replicate (u.length - lead u - v.length) false) = true := by
  decide +kernel

private theorem trim_core {u : List Bool} (h8 : u.length ≤ 8) (hall : ¬ u.all (! ·) = true) :
    (trimFalse u ∈ (shortCores ++ fiveCores) ++ sixCores ∨
      ∃ q ∈ eightBounds, q.1 = trimFalse u ∧ sharpenedCoreBound (trimFalse u) = q.2) ∧
    0 < (trimFalse u).length ∧
    ∃ a b, u = List.replicate a false ++ trimFalse u ++ List.replicate b false := by
  have hc := List.all_eq_true.mp trim_core_check u (mem_wordsLe8 h8)
  simp only [hall, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at hc
  exact ⟨hc.1.1, hc.1.2, _, _, hc.2⟩

private theorem six_le_paddedBound_le8_check : wordsLe8.all (fun u =>
    decide (6 ≤ paddedBound u)) = true := by
  decide +kernel

private theorem paddedBound_le_17_le4_check : ((List.range 5).flatMap Rule30Jen.allLists).all (fun u =>
    decide (paddedBound u ≤ 17)) = true := by
  decide +kernel

private theorem paddedBound_le_33_le8_check : wordsLe8.all (fun u =>
    decide (paddedBound u ≤ 33)) = true := by
  decide +kernel

/-- Universal lower bound `6 ≤ paddedBound u` for every tail `u : List Bool`. -/
theorem six_le_paddedBound (u : List Bool) : 6 ≤ paddedBound u := by
  by_cases h8 : u.length ≤ 8
  · exact decide_eq_true_eq.mp
      (List.all_eq_true.mp six_le_paddedBound_le8_check u (mem_wordsLe8 h8))
  · unfold paddedBound
    rw [ite_eq_right h8]
    split
    · omega
    · split
      · omega
      · have := Rule30BlocksBeforeWhite.enough_ge u.length
        unfold tailBound safeTailBound longTailBound Rule30MixedWhitePadding.white Rule30Certificates.LinearWhitePadding.gap
        repeat' split
        all_goals omega

/-- Every tail `u` of at most eight cells satisfies `paddedBound u ≤ 33`. -/
theorem paddedBound_le_33_of_len_le_8 (u : List Bool) (h8 : u.length ≤ 8) :
    paddedBound u ≤ 33 :=
  decide_eq_true_eq.mp (List.all_eq_true.mp paddedBound_le_33_le8_check u (mem_wordsLe8 h8))

/-- Every tail `u` of length `≤ 4` satisfies `paddedBound u ≤ 17`. -/
theorem paddedBound_le_17_of_len_le_4 (u : List Bool) (h4 : u.length ≤ 4) :
    paddedBound u ≤ 17 := by
  have hmem : u ∈ (List.range 5).flatMap Rule30Jen.allLists := List.mem_flatMap.mpr
    ⟨u.length, List.mem_range.mpr (by omega), Rule30Jen.mem_allLists u⟩
  exact decide_eq_true_eq.mp (List.all_eq_true.mp paddedBound_le_17_le4_check u hmem)

/-- **Every tail in every column**: a tail of at least one cell is excluded from `longTailBound` white ticks on, in every column of
every left-finite configuration. -/
theorem excluded_longTailBound {u : List Bool} {r : Nat} (h0 : 0 < u.length)
    (hr : longTailBound u.length ≤ r) : Rule30StripTrees.Excluded30 (List.replicate r false ++ u) := by
  -- the bound of `Rule30BlocksBeforeWhite`, for a tail with a black cell
  have far (hq : Rule30BlocksBeforeWhite.enough u.length ≤ r) (h17 : 17 ≤ r) :
      Rule30StripTrees.Excluded30 (List.replicate r false ++ u) := by
    by_cases hb : true ∈ u
    · intro x lo hlo hzero i hw
      obtain ⟨T, hT⟩ := Rule30WordRotation.eventuallyWord_swap (by simp; omega) hw
      exact Rule30BlocksBeforeWhite.padded_excluded hb hq hlo hzero i T fun s => by
        simpa using hT (T+s) (by omega)
    · have hu : u = List.replicate u.length false := List.eq_replicate_iff.2 ⟨rfl, fun b hbu => by
        cases b with
        | false => rfl
        | true => exact absurd hbu hb⟩
      intro x lo hlo hzero i hw
      rw [hu, replicate_append_false] at hw
      exact no_short_tail_leftFinite_17 hlo hzero i [] (by simp) (r+u.length) (by omega) (by simpa using hw)
  unfold longTailBound at hr
  split at hr
  · have := Rule30MixedWhitePadding.excluded_blocks_white (by assumption) [(r, u)] (by simp) (by simpa using hr)
    simpa [Rule30StripTrees.padded] using this.rule30
  split at hr
  · have := Rule30LinearWhitePadding.excluded_medium_blocks (by assumption) [(r, u)] (by simp) (by simpa using hr)
    simpa [Rule30StripTrees.padded] using this.rule30
  split at hr
  · have := Rule30LinearWhitePadding.excluded_long_blocks h0 (by assumption) [(r, u)] (by simp) (by simpa using hr)
    simpa [Rule30StripTrees.padded] using this.rule30
  · have := Rule30BlocksBeforeWhite.enough_ge u.length
    exact far hr (by omega)

/-- **One long white run in a period.** A column of a left-finite configuration with period `P` from some tick on has no `r < P`
white ticks in a row if `longTailBound (P - r) ≤ r`. -/
theorem no_period_with_long_white_run {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) {T P a r : Nat}
    (hper : ∀ t, T ≤ t → evol x (t + P) i = evol x t i) (ha : T ≤ a) (hrP : r < P) (hr : longTailBound (P - r) ≤ r)
    (hwhite : ∀ s, s < r → evol x (a + s) i = false) : False :=
  excluded_longTailBound (by simp; omega) (by simpa using hr) hlo hzero i
    (eventuallyWord_of_period i (by omega) hper ha (by omega) hwhite)

/-- A column of a left-finite configuration with period `P` from some tick on has no `P` white ticks in a row. -/
theorem white_run_lt_period {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) {T P a r : Nat} (hP : 0 < P)
    (hper : ∀ t, T ≤ t → evol x (t + P) i = evol x t i) (ha : T ≤ a) (hwhite : ∀ s, s < r → evol x (a + s) i = false) : r < P := by
  refine Nat.lt_of_not_le fun hrP => ?_
  -- the column would be white for ever
  have white : ∀ t, a ≤ t → evol x t i = false := fun t ht => by
    have h := Rule30Jen.periodic_mul (f := fun t => evol x t i) (T := T) (P := P) hper ((t-a)/P) (a+(t-a)%P) (by omega)
    have e := Nat.div_add_mod (t-a) P
    rw [Nat.mul_comm] at e
    have l := Nat.mod_lt (t-a) hP
    rw [show a+(t-a)%P+(t-a)/P*P = t by omega] at h
    exact h.trans (hwhite _ (by omega))
  exact no_period_with_long_white_run hlo hzero i (T := a) (P := 49) (a := a) (r := 48)
    (fun t ht => by rw [white _ ht, white _ (by omega)]) (Nat.le_refl _) (by decide) (by decide) fun s _ => white _ (by omega)

/-- **Less than 23 of 25 ticks in one white run.** If a column of a left-finite configuration has a period `P ≤ 3762` from some tick on, then every
white run from there on has fewer than `23 P / 25` ticks. This holds for every period if at most `300` ticks of it are outside the run. -/
theorem white_run_lt_of_period {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) {T P a r : Nat} (hP : 0 < P) (hP' : P ≤ 3762 ∨ P ≤ r + 300)
    (hper : ∀ t, T ≤ t → evol x (t + P) i = evol x t i) (ha : T ≤ a)
    (hwhite : ∀ s, s < r → evol x (a + s) i = false) : 25 * r < 23 * P := by
  have hrP := white_run_lt_period hlo hzero i hP hper ha hwhite
  by_cases h : P - r ≤ 300
  · refine Nat.lt_of_not_le fun hlt => ?_
    by_cases h1 : P - r = 1
    · have word := eventuallyWord_of_period i hP hper ha (by omega) hwhite
      have black : evol x (a+r) i = true := by
        cases c : evol x (a+r) i
        · refine absurd (white_run_lt_period hlo hzero i hP hper ha (r := r+1) fun s hs => ?_) (by omega)
          by_cases e : s = r
          · rw [e]; exact c
          · exact hwhite s (by omega)
        · rfl
      have word : Rule30FiniteStrips.EventuallyWord x i (List.replicate r false ++ [true]) := by simpa [h1, black, List.range_succ] using word
      exact not_eventually_fparam_word_leftmost hlo hzero i false 12 [true] 8 2 (by decide) (by decide) (by decide +kernel) r (by omega) word
    by_cases h4 : P - r ≤ 4
    · exact no_short_tail_leftFinite_17 hlo hzero i _ (by simpa using h4) r (by omega) (eventuallyWord_of_period i hP hper ha (by omega) hwhite)
    refine no_period_with_long_white_run hlo hzero i hper ha hrP ?_ hwhite
    rw [longTailBound, ite_eq_left h]
    have := Rule30MixedWhitePadding.white_le (N := P - r) (by omega)
    omega
  · omega

/-- Every tail `u` of `2` to `300` cells satisfies `paddedBound u ≤ 17 * u.length / 2 + 38` and `paddedBound u ≤ 23 * u.length / 2`. -/
theorem paddedBound_le_linear (u : List Bool) (h0 : 1 < u.length) (hN : u.length ≤ 300) :
    paddedBound u ≤ 17 * u.length / 2 + 38 ∧ paddedBound u ≤ 23 * u.length / 2 := by
  by_cases h4 : u.length ≤ 4
  · have := paddedBound_le_17_of_len_le_4 u h4
    omega
  by_cases h8 : u.length ≤ 8
  · have := paddedBound_le_33_of_len_le_8 u h8
    omega
  unfold paddedBound
  rw [ite_eq_right h8]
  split
  · omega
  split
  · omega
  have h := tailBound_le u
  rw [longTailBound, ite_eq_left hN] at h
  have := Rule30MixedWhitePadding.white_le (N := u.length) (by omega)
  omega

/-- **Every harmless tail of more than eight cells**, of any length: `paddedBound u` is at most `7 ⌈|u| / 2⌉ + 1 + max (level u) (2 ⌈|u| / 2⌉ + 1)`. -/
theorem paddedBound_le_safe (u : List Bool) (h8 : 8 < u.length) (safe : Rule30EndingsOfEveryLength.Safe 118 u = true) :
    paddedBound u ≤ safeTailBound u := by
  unfold paddedBound
  rw [ite_eq_right (by omega)]
  split
  · unfold safeTailBound; omega
  split
  · unfold safeTailBound; omega
  rw [tailBound, ite_eq_left safe]
  exact Nat.min_le_right _ _

/-- **Every tail in every column**: a tail is excluded from `tailBound` white ticks on. -/
theorem excluded_tailBound {u : List Bool} {r : Nat} (h0 : 0 < u.length) (hr : tailBound u ≤ r) :
    Rule30StripTrees.Excluded30 (List.replicate r false ++ u) := by
  by_cases hl : longTailBound u.length ≤ r
  · exact excluded_longTailBound h0 hl
  unfold tailBound at hr
  split at hr
  · rename_i safe
    have safe : Rule30EndingsOfEveryLength.Safe (level u) u = true := by unfold level; split <;> assumption
    exact (Rule30EndingsOfEveryLength.excluded_tail (Rule30EndingsOfEveryLength.noBlackRow_of_safe safe) (show safeTailBound u ≤ r by omega)).rule30
  · omega

/-- **No padded word**: for every tail `u`, the center column of the single seed is not
eventually the repeating word `0^r u` once `paddedBound u ≤ r`, whatever the transient. -/
theorem no_padded_word (u : List Bool) (r : Nat) (hr : paddedBound u ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ u) := by
  by_cases h8 : u.length ≤ 8
  · by_cases hall : u.all (! ·) = true
    · apply not_eventuallyWord_all_white
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (List.mem_replicate.mp hb).2
      · have := List.all_eq_true.mp hall b hb
        cases b <;> simp_all
    · obtain ⟨hv, hvpos, a, b, heq⟩ := trim_core h8 hall
      have hr_v : sharpenedCoreBound (trimFalse u) ≤ r := by
        simpa [paddedBound, h8, hall] using hr
      generalize trimFalse u = v at hv hvpos heq hr_v
      intro hword
      rw [heq] at hword
      have hw : EventuallyWord
          ((List.replicate r false ++ List.replicate a false ++ v) ++ List.replicate b false) := by
        simpa only [List.append_assoc] using hword
      have hpos : 0 < ((List.replicate r false ++ List.replicate a false ++ v) ++
          List.replicate b false).length := by
        simp only [List.length_append, List.length_replicate]; omega
      have hrot := eventuallyWord_swap hpos hw
      have hlist : List.replicate b false ++ (List.replicate r false ++ List.replicate a false ++ v) =
          List.replicate (b + (r + a)) false ++ v := by
        rw [replicate_append_false, ← List.append_assoc, replicate_append_false]
      rw [hlist] at hrot
      rcases hv with hv | ⟨q, hq, rfl, hb⟩
      · exact no_sharpened_core_seed v hv (b + (r + a)) (by omega) hrot
      · exact (excluded_eight q hq (b + (r + a)) (by omega)).center hrot
  · by_cases h9a : u = [true, false, true, true, true, true, false, true, true]
    · subst h9a
      have hq : 6 ≤ r := by
        unfold paddedBound at hr
        simpa using hr
      simpa [Rule30ShieldDiodeMixtures.tail101111011] using
        Rule30ShieldDiodeMixtures.not_eventually_white6_101111011_center r hq
    · by_cases hb : u = List.replicate u.length true
      · have hq : 17 ≤ r := by
          unfold paddedBound at hr
          rwa [ite_eq_right h8, ite_eq_right h9a,
            ite_eq_left hb] at hr
        have hlen : 3 ≤ u.length := by omega
        have hno := no_padded_word_black u.length hlen r hq
        rwa [← hb] at hno
      · have hq : tailBound u ≤ r := by
          unfold paddedBound at hr
          rwa [ite_eq_right h8, ite_eq_right h9a,
            ite_eq_right hb] at hr
        exact (excluded_tailBound (by omega) hq).center

/-! ## Two-sided split and post-padded exclusions for `paddedBound u` -/

/-- **Two-Sided Split and Post-Padded Word Exclusions for `paddedBound u` (`seven_le_paddedBound_and_no_split_padded_word`).** -/
theorem seven_le_paddedBound_and_no_split_padded_word (u : List Bool) (a b : Nat)
    (hpos : 1 ≤ a + b + u.length) (hab : paddedBound u ≤ a + b) :
    ¬ EventuallyWord ((List.replicate a false ++ u) ++ List.replicate b false) ∧
    ¬ EventuallyWord (u ++ List.replicate (a + b) false) := by
  refine ⟨fun hword => ?_, fun hword => ?_⟩
  · have hlen : 0 < ((List.replicate a false ++ u) ++ List.replicate b false).length := by
      simp only [List.length_append, List.length_replicate]; omega
    have hrot := eventuallyWord_swap hlen hword
    rw [← List.append_assoc, replicate_append_false b a] at hrot
    exact no_padded_word u (b + a) (by omega) hrot
  · have hlen : 0 < (u ++ List.replicate (a + b) false).length := by
      simp only [List.length_append, List.length_replicate]; omega
    have hrot := eventuallyWord_swap hlen hword
    exact no_padded_word u (a + b) hab hrot

private theorem sharpenedCoreBound_le_22_sixCores_check :
    sixCores.all (fun v => decide (sharpenedCoreBound v ≤ 22)) = true := by
  decide +kernel

/-- Every six-cell black-ended core `v` has `sharpenedCoreBound v ≤ 22`. -/
theorem sharpenedCoreBound_le_22 (v : List Bool) (hv : v ∈ sixCores) :
    sharpenedCoreBound v ≤ 22 :=
  decide_eq_true_eq.mp (List.all_eq_true.mp sharpenedCoreBound_le_22_sixCores_check v hv)

/-- **Six-cell cores in every column.** For every configuration `x` with a leftmost black cell,
every column `j`, every six-cell black-ended core `v` and every `r ≥ sharpenedCoreBound v`, the
column `j` of `x` is not eventually the repeated word `0^r v`. -/
theorem no_six_core_leftFinite {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (v : List Bool) (hv : v ∈ sixCores) (r : Nat) (hr : sharpenedCoreBound v ≤ r) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate r false ++ v) := by
  simp only [sixCores, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_eventually_fparam_word_leftmost hlo hzero j false 17 [true, false, false, false, false, true] 11 3
      (by decide) (by decide) cert_100001 r (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedStratifiedSix.not_eventually_0q_100011_ge13 hlo hzero j r (by simpa [sharpenedCoreBound] using hr)
  · exact not_eventually_fparam_word_leftmost hlo hzero j false 16 [true, false, false, true, false, true] 8 3
      (by decide) (by decide) cert_100101 r (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedLayeredA.not_eventually_0q_100111_ge17 hlo hzero j r (by simpa [sharpenedCoreBound] using hr)
  · exact not_eventually_fparam_word_leftmost hlo hzero j false 9 [true, false, true, false, false, true] 8 4
      (by decide) (by decide) cert_101001 r (by simpa [sharpenedCoreBound] using hr)
  · exact excluded_101011 r (by simpa [sharpenedCoreBound] using hr) hlo hzero j
  · exact excluded_101101 r (by simpa [sharpenedCoreBound] using hr) hlo hzero j
  · exact not_eventually_fparam_word_leftmost hlo hzero j false 9 [true, false, true, true, true, true] 6 2
      (by decide) (by decide) cert_101111 r (by simpa [sharpenedCoreBound] using hr)
  · exact excluded_110001 r (by simpa [sharpenedCoreBound] using hr) hlo hzero j
  · exact not_eventually_fparam_word_leftmost hlo hzero j false 8 [true, true, false, false, true, true] 9 2
      (by decide) (by decide) cert_110011 r (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedLayeredB.not_eventually_0q_110101_ge14 hlo hzero j r (by simpa [sharpenedCoreBound] using hr)
  · exact not_eventually_zeros_110111_ge9_leftmost hlo hzero j r (by simpa [sharpenedCoreBound] using hr)
  · exact Rule30Certificates.PaddedStratifiedSix.not_eventually_0q_111001_ge15 hlo hzero j r (by simpa [sharpenedCoreBound] using hr)
  · exact excluded_111011 r (by simpa [sharpenedCoreBound] using hr) hlo hzero j
  · exact excluded_111101 r (by simpa [sharpenedCoreBound] using hr) hlo hzero j
  · exact Rule30Certificates.PaddedStratifiedSix.not_eventually_0q_111111_ge14 hlo hzero j r (by simpa [sharpenedCoreBound] using hr)

/-- For every configuration `x` with a leftmost black cell, every column `j`, every six-cell
black-ended core `v` and every `r ≥ 22`, the column `j` of `x` is not eventually `0^r v`. -/
theorem no_six_core_leftFinite_22 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (v : List Bool) (hv : v ∈ sixCores) (r : Nat) (hr : 22 ≤ r) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate r false ++ v) :=
  no_six_core_leftFinite hlo hzero j v hv r (Nat.le_trans (sharpenedCoreBound_le_22 v hv) hr)

/-- The centre column of the single seed is not eventually `0^r v` for any six-cell black-ended
core `v` and any `r ≥ 22`. -/
theorem no_six_core_ge_22 (v : List Bool) (hv : v ∈ sixCores) (r : Nat) (hr : 22 ≤ r) :
    ¬ EventuallyWord (List.replicate r false ++ v) := by
  intro hew
  have hlo : seed0 0 = true := rfl
  have hzero : ∀ p, p < 0 → seed0 p = false := fun p hp => by
    unfold seed0; simp [show p ≠ 0 by omega]
  exact no_six_core_leftFinite_22 hlo hzero 0 v hv r hr
    ((Rule30StratifiedStripCertificates.eventuallyWordAt_seed0_iff _).2 hew)

private theorem sharpenedCoreBound_le_20_check :
    sixCores.all (fun v => decide (sharpenedCoreBound v ≤ 20)) = true := by
  decide +kernel

/-- Every six-cell black-ended core `v` has `sharpenedCoreBound v ≤ 20`. -/
theorem sharpenedCoreBound_le_20 (v : List Bool) (hv : v ∈ sixCores) :
    sharpenedCoreBound v ≤ 20 :=
  decide_eq_true_eq.mp (List.all_eq_true.mp sharpenedCoreBound_le_20_check v hv)

/-- Every six-cell black-ended core is excluded for `r ≥ 20`, in every column of every left-finite
configuration. -/
theorem no_six_core_leftFinite_20 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (v : List Bool) (hv : v ∈ sixCores) (r : Nat) (hr : 20 ≤ r) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate r false ++ v) :=
  no_six_core_leftFinite hlo hzero j v hv r (Nat.le_trans (sharpenedCoreBound_le_20 v hv) hr)

/-- The five-cell black-ended cores in every column of every left-finite configuration. -/
theorem no_five_core_leftFinite_24 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (v : List Bool) (hv : v ∈ fiveCores) (r : Nat) (hr : 24 ≤ r) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate r false ++ v) := by
  simp only [fiveCores, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (excluded_10001 r (by omega)).rule30 hlo hzero j
  · exact not_eventually_fparam_word_leftmost hlo hzero j false 8 _ 9 4
      (by decide) (by decide) cert_10011 r (by omega)
  · exact (excluded_10101 r hr).rule30 hlo hzero j
  · exact not_eventually_fparam_word_leftmost hlo hzero j false 9 _ 8 3
      (by decide) (by decide) cert_10111 r (by omega)
  · exact not_eventually_fparam_word_leftmost hlo hzero j false 18 _ 10 2
      (by decide) (by decide) cert_11001 r (by omega)
  · exact not_eventually_fparam_word_leftmost hlo hzero j false 9 _ 6 2
      (by decide) (by decide) cert_11011 r (by omega)
  · exact Rule30Certificates.PaddedStratifiedShort.not_eventually_0q_11101_ge8 hlo hzero j r
      (by omega)
  · exact Rule30Certificates.PaddedStratifiedShort.not_eventually_0q_11111_ge8 hlo hzero j r
      (by omega)

/-- **Every tail of at most six cells** after a white run of at least 24 ticks, in every column of
every configuration with a leftmost black cell. The bound 24 comes from `10101` alone. -/
theorem no_six_tail_leftFinite_24 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (u : List Bool) (hu : u.length ≤ 6) (r : Nat) (hr : 24 ≤ r) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate r false ++ u) := by
  intro hword
  rcases Rule30SixTailReduction.decomposition u hu with hz | ⟨a, b, v, hv, he⟩
  · refine no_short_tail_leftFinite_17 hlo hzero j [] (by decide) (r + u.length) (by omega) ?_
    rwa [List.eq_replicate_of_mem hz, List.replicate_append_replicate,
      ← List.append_nil (List.replicate _ _)] at hword
  · rw [he] at hword
    have hw : Rule30FiniteStrips.EventuallyWord x j
        ((List.replicate r false ++ List.replicate a false ++ v) ++ List.replicate b false) := by
      simpa only [List.append_assoc] using hword
    have hrot := Rule30WordRotation.eventuallyWord_swap (by simp; omega) hw
    rw [show List.replicate b false ++ (List.replicate r false ++ List.replicate a false ++ v) =
        List.replicate (b + (r + a)) false ++ v by
      rw [List.replicate_append_replicate, ← List.append_assoc,
        List.replicate_append_replicate]] at hrot
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · have hlen : v.length ≤ 4 := by
          simp only [shortCores, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact no_short_tail_leftFinite_17 hlo hzero j v hlen _ (by omega) hrot
      · exact no_five_core_leftFinite_24 hlo hzero j v hv _ (by omega) hrot
    · exact no_six_core_leftFinite_20 hlo hzero j v hv _ (by omega) hrot

/-! ## White runs of different lengths -/

section VariedRuns
open Rule30FiniteMaskedJen Rule30ParametricStripCertificates
open Rule30StripTrees (Excluded30 blocks padded)

/-- The strip of `K` cells right of column `j` at tick `t` is in the set `S`. -/
def InAt (x : Int → Bool) (j : Int) (K t S : Nat) : Prop :=
  ∃ c, EncAt x K t j c ∧ S.testBit c = true

section
variable {x : Int → Bool} {j : Int} {K r0 : Nat} {u : List Bool}

theorem InAt.full (t : Nat) : InAt x j K t (fullSet K) := by
  have h := encAt_encRowAt x K t j
  exact ⟨_, h, by unfold fullSet; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h.1⟩

theorem InAt.word {t S : Nat} {w : List Bool} (h : InAt x j K t S) (hw : ReadsAt x j t w) :
    InAt x j K (t + w.length) (fapplyWord K w S) := by
  obtain ⟨c, hc, hS⟩ := h
  exact encAt_fapplyWord w t c S hc hS hw

theorem InAt.white {t S n m : Nat} (h : InAt x j K t S) (hm : m ≤ n)
    (hS : fsubsetB (fimage K false (fiterAtLeast K false m S)) (fiterAtLeast K false m S) = true)
    (hw : ReadsAt x j t (List.replicate n false)) :
    InAt x j K (t + n) (fiterAtLeast K false m S) := by
  obtain ⟨c, hc, h⟩ := h
  exact encAt_fiterAtLeast hm hS hc h fun s hs => by
    rw [hw s (by simpa using hs), getD_replicate false n s hs]

/-- One block takes the set at its start to `fabsPeriod`, whatever its white run is. -/
theorem InAt.block {t S r : Nat} (h : InAt x j K t S) (hr : r0 ≤ r)
    (hS : fsubsetB (fimage K false (fiterAtLeast K false r0 S)) (fiterAtLeast K false r0 S) = true)
    (hw : ReadsAt x j t (padded r u)) :
    InAt x j K (t + (padded r u).length) (fabsPeriod K false r0 u S) := by
  have h2 := readsAt_right hw
  rw [List.length_replicate] at h2
  have := (h.white hr hS (readsAt_left hw)).word h2
  rwa [Nat.add_assoc, show r + u.length = (padded r u).length by simp [padded]] at this

/-- The strips at tick `s` of a block with white run `r`. -/
def phaseSet (K r0 : Nat) (u : List Bool) (S r s : Nat) : Nat :=
  if s < r0 - 1 then fapplyWord K (List.replicate s false) S
  else if s < r then fiterAtLeast K false (r0 - 1) S
  else fapplyWord K (u.take (s - r)) (fiterAtLeast K false r0 S)

/-- "Column or right neighbor black" at tick `s` of a block with white run `r`. -/
def reading (K r0 : Nat) (u : List Bool) (S r s : Nat) : Bool :=
  (padded r u).getD s false || !fcolConst0 K (phaseSet K r0 u S r s)

/-- The same along a list of blocks. -/
def readings (K r0 : Nat) (u : List Bool) (S : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | r :: rs, s => if s < (padded r u).length then reading K r0 u S r s
      else readings K r0 u S rs (s - (padded r u).length)

theorem InAt.orCol {t S : Nat} {b : Bool} (h : InAt x j K t S) (hK : 1 ≤ K) (hb : evol x t j = b)
    (hc : (b || fcolConst0 K S || fcolConst1 K S) = true) : orCol x j t = (b || !fcolConst0 K S) := by
  obtain ⟨c, hc', hS⟩ := h
  have cell : evol x t (j + 1) = c.testBit 0 := by rw [hc'.2 0 (by omega)]; congr 1; omega
  unfold Rule30FiniteMaskedJen.orCol
  rw [hb, cell]
  cases b
  · rw [Bool.false_or] at hc
    cases h0 : fcolConst0 K S
    · rw [h0, Bool.false_or] at hc
      rw [fcolConst1_spec hc hc'.1 hS]; rfl
    · rw [fcolConst0_spec h0 hc'.1 hS]; rfl
  · rfl

theorem readsAt_white {t r n : Nat} (hw : ReadsAt x j t (padded r u)) (hn : n ≤ r) :
    ReadsAt x j t (List.replicate n false) := by
  intro i hi
  rw [List.length_replicate] at hi
  rw [hw i (by simp [padded]; omega), padded, getD_replicate_append_left false u r i (by omega),
    getD_replicate false n i hi]

/-- The conditions that `fparamStripCert` checks for the set `S` of strips at the start of a block. -/
structure Settled (K r0 : Nat) (u : List Bool) (S : Nat) : Prop where
  stay : fsubsetB (fimage K false (fiterAtLeast K false r0 S)) (fiterAtLeast K false r0 S) = true
  back : fsubsetB (fapplyWord K u (fiterAtLeast K false r0 S)) S = true
  run : frunPhasesForced K false r0 S = true
  tail : ∀ i, i < u.length →
    (u.getD i false || fcolConst0 K (fapplyWord K (u.take i) (fiterAtLeast K false r0 S)) ||
      fcolConst1 K (fapplyWord K (u.take i) (fiterAtLeast K false r0 S))) = true

theorem Settled.next {S t r : Nat} (c : Settled K r0 u S) (h : InAt x j K t S) (hr : r0 ≤ r)
    (hw : ReadsAt x j t (padded r u)) : InAt x j K (t + (padded r u).length) S := by
  obtain ⟨a, ha, hS⟩ := h.block hr c.stay hw
  exact ⟨a, ha, fsubsetB_spec c.back hS⟩

theorem Settled.reading {S t r s : Nat} (c : Settled K r0 u S) (hK : 1 ≤ K) (h : InAt x j K t S)
    (hr : r0 ≤ r) (hw : ReadsAt x j t (padded r u)) (hs : s < (padded r u).length) :
    orCol x j (t + s) = Rule30PaddedWords.reading K r0 u S r s := by
  have hlen : (padded r u).length = r + u.length := by simp [padded]
  obtain ⟨hstay, hpre, hcon⟩ := frunPhasesForced_of_ne_true c.run (by decide)
  have hb := hw s hs
  unfold Rule30PaddedWords.reading phaseSet
  by_cases h1 : s < r0 - 1
  · have hwhite : (padded r u).getD s false = false :=
      getD_replicate_append_left false u r s (by omega)
    have hi := h.word (readsAt_white (n := s) hw (by omega))
    rw [List.length_replicate] at hi
    rw [ite_eq_left h1]
    refine hi.orCol hK hb ?_
    rw [hwhite, Bool.false_or]
    exact List.all_eq_true.mp hpre s (List.mem_range.mpr h1)
  · rw [ite_eq_right h1]
    by_cases h2 : s < r
    · have hwhite : (padded r u).getD s false = false :=
        getD_replicate_append_left false u r s h2
      rw [ite_eq_left h2]
      refine (h.white (n := s) (by omega) hstay (readsAt_white hw (by omega))).orCol hK hb ?_
      rw [hwhite, Bool.false_or]
      exact hcon
    · rw [ite_eq_right h2]
      have e : (padded r u).getD s false = u.getD (s - r) false := by
        have := getD_replicate_append_right false u r (s - r)
        rwa [show r + (s - r) = s by omega] at this
      have hu := readsAt_right hw
      rw [List.length_replicate] at hu
      have hi := (h.white hr c.stay (readsAt_white hw (Nat.le_refl r))).word (readsAt_take hu (s - r))
      rw [List.length_take, Nat.min_eq_left (by omega), show t + r + (s - r) = t + s by omega] at hi
      refine hi.orCol hK hb ?_
      rw [e]
      exact c.tail (s - r) (by omega)

/-- Along a list of blocks the readings depend on the list and the tick only. -/
theorem Settled.list {S : Nat} (c : Settled K r0 u S) (hK : 1 ≤ K) : ∀ (rs : List Nat) (t : Nat),
    InAt x j K t S → (∀ r, r ∈ rs → r0 ≤ r) → ReadsAt x j t (blocks u rs) →
      ∀ s, s < (blocks u rs).length → orCol x j (t + s) = readings K r0 u S rs s
  | [], _, _, _, _, s, hs => absurd hs (by simp [blocks])
  | r :: rs, t, h, hr, hw, s, hs => by
    have e : blocks u (r :: rs) = padded r u ++ blocks u rs := by simp [blocks]
    rw [e] at hw hs
    have hw1 := readsAt_left hw
    have hr1 := hr r (by simp)
    unfold readings
    by_cases h1 : s < (padded r u).length
    · rw [ite_eq_left h1]; exact c.reading hK h hr1 hw1 h1
    · rw [ite_eq_right h1]
      have := c.list hK rs (t + (padded r u).length) (c.next h hr1 hw1)
        (fun q hq => hr q (by simp [hq])) (readsAt_right hw) (s - (padded r u).length)
        (by rw [List.length_append] at hs; omega)
      rwa [show t + (padded r u).length + (s - (padded r u).length) = t + s by omega] at this

/-- At most `k` more blocks lead to the set `S`. -/
def Within (x : Int → Bool) (j : Int) (K r0 : Nat) (u : List Bool) (S k t : Nat) : Prop :=
  ∃ i A, i ≤ k ∧ InAt x j K t A ∧ fwarmupClosed K false r0 u i A = true ∧
    fiterAbsPeriod K false r0 u i A = S

theorem Within.next {S k t r : Nat} (c : Settled K r0 u S) (h : Within x j K r0 u S k t)
    (hr : r0 ≤ r) (hw : ReadsAt x j t (padded r u)) :
    Within x j K r0 u S (k - 1) (t + (padded r u).length) := by
  obtain ⟨i, A, hi, hA, hc, hS⟩ := h
  cases i with
  | zero =>
    have hS : A = S := hS
    subst hS
    exact ⟨0, A, by omega, c.next hA hr hw, rfl, rfl⟩
  | succ i =>
    unfold fwarmupClosed at hc
    rw [Bool.and_eq_true] at hc
    exact ⟨i, _, by omega, hA.block hr hc.1 hw, hc.2, hS⟩

theorem Within.list {S : Nat} (c : Settled K r0 u S) : ∀ (rs : List Nat) (k t : Nat),
    Within x j K r0 u S k t → (∀ r, r ∈ rs → r0 ≤ r) → ReadsAt x j t (blocks u rs) →
      Within x j K r0 u S (k - rs.length) (t + (blocks u rs).length)
  | [], _, _, h, _, _ => by simpa [blocks] using h
  | r :: rs, k, t, h, hr, hw => by
    have e : blocks u (r :: rs) = padded r u ++ blocks u rs := by simp [blocks]
    rw [e] at hw ⊢
    have := Within.list c rs (k - 1) _ (h.next c (hr r (by simp)) (readsAt_left hw))
      (fun q hq => hr q (by simp [hq])) (readsAt_right hw)
    rw [List.length_append, ← Nat.add_assoc, List.length_cons,
      show k - (rs.length + 1) = k - 1 - rs.length by omega]
    exact this

end

/-- **White runs of different lengths.** If `fparamStripCert` holds for the tail `u` from `r0` white ticks on,
every nonempty list of blocks `0^r u` with `r ≥ r0` is excluded, in every column of every row with a
leftmost black cell. The white runs of the blocks may differ. -/
theorem excluded_blocks_of_fparam {r0 K k : Nat} {u : List Bool} (hK : 1 ≤ K) (hr0 : 1 ≤ r0)
    (hcert : fparamStripCert false r0 u K k = true) (rs : List Nat) (hne : rs ≠ [])
    (hrs : ∀ r, r ∈ rs → r0 ≤ r) : Excluded30 (blocks u rs) := by
  intro x lo hlo hzero j ⟨T, hT⟩
  let S := fiterAbsPeriod K false r0 u k (fullSet K)
  unfold fparamStripCert at hcert
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨hwarm, hstay⟩, hback⟩, hrun⟩, htail⟩ := hcert
  have c : Settled K r0 u S := ⟨hstay, hback, hrun, fun i hi =>
    List.all_eq_true.mp htail i (List.mem_range.mpr hi)⟩
  have hlen : 0 < (blocks u rs).length := by
    cases rs with
    | nil => exact absurd rfl hne
    | cons r rs =>
      have := hrs r (by simp)
      simp only [blocks, padded, List.flatMap_cons, List.length_append, List.length_replicate]; omega
  have hrl : 1 ≤ rs.length := by cases rs <;> simp_all
  generalize hL : (blocks u rs).length = L at hlen
  have reads : ∀ m, ReadsAt x j (T + m * L) (blocks u rs) := fun m i hi => by
    rw [hL] at hi
    rw [hT _ (by omega), hL, show T + m * L + i - T = i + m * L by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi]
  have within : ∀ m, Within x j K r0 u S (k - m) (T + m * L) := by
    intro m
    induction m with
    | zero => exact ⟨k, fullSet K, by omega, InAt.full _, hwarm, rfl⟩
    | succ m ih =>
      obtain ⟨i, A, hi, h⟩ := ih.list c rs _ _ hrs (reads m)
      rw [hL] at h
      exact ⟨i, A, by omega, by rwa [show T + (m + 1) * L = T + m * L + L by rw [Nat.succ_mul]; omega]⟩
  have inS : ∀ m, k ≤ m → InAt x j K (T + m * L) S := fun m hm => by
    obtain ⟨i, A, hi, hA, _, hS⟩ := within m
    obtain rfl : i = 0 := by omega
    have hS : A = S := hS
    rwa [hS] at hA
  have read : ∀ t, T + k * L ≤ t → orCol x j t = readings K r0 u S rs ((t - T) % L) := fun t ht => by
    have hd := Nat.div_add_mod (t - T) L
    have hm : k ≤ (t - T) / L := (Nat.le_div_iff_mul_le hlen).2 (by omega)
    have := c.list hK rs _ (inS _ hm) hrs (reads _) ((t - T) % L) (by rw [hL]; exact Nat.mod_lt _ hlen)
    rwa [Nat.mul_comm, show T + L * ((t - T) / L) + (t - T) % L = t by omega] at this
  refine orCol_not_eventuallyPeriodic hlo hzero j ⟨T, L, hlen, fun t ht => ?_⟩
    ⟨T + k * L, L, hlen, fun t ht => ?_⟩
  · show evol x (t + L) j = evol x t j
    rw [hT t ht, hT (t + L) (by omega), hL, show t + L - T = (t - T) + L by omega, Nat.add_mod_right]
  · show orCol x j (t + L) = orCol x j t
    rw [read t ht, read (t + L) (by omega), show t + L - T = (t - T) + L by omega, Nat.add_mod_right]

/-- Tails of at most seven cells for `rowOK`, in two parts to save memory. With `eightRows` and `blockTrees` they are all
black-ended tails of at most eight cells. -/
def shortRows : List (Nat × Nat × Nat × Nat) := [
  (0b1, 10, 8, 2), (0b11, 9, 6, 2), (0b101, 11, 9, 2), (0b1001, 18, 8, 2), (0b1011, 11, 6, 2),
  (0b1101, 11, 7, 2), (0b1111, 12, 10, 2), (0b10001, 18, 11, 2), (0b10011, 9, 6, 2),
  (0b10111, 11, 8, 2), (0b11001, 19, 9, 2), (0b11011, 9, 6, 2), (0b11101, 11, 9, 2),
  (0b11111, 17, 10, 2), (0b100001, 18, 11, 2), (0b100011, 16, 8, 2), (0b100101, 18, 8, 2),
  (0b100111, 18, 8, 2), (0b101001, 11, 8, 2), (0b101011, 11, 6, 2), (0b101101, 18, 10, 2),
  (0b101111, 9, 6, 2), (0b110011, 9, 6, 2), (0b110101, 18, 8, 2), (0b110111, 11, 8, 2),
  (0b111001, 18, 8, 2), (0b111011, 18, 8, 2), (0b111101, 26, 12, 2), (0b111111, 16, 8, 2),
  (0b1011011, 9, 6, 2), (0b1101001, 18, 8, 2), (0b1111111, 19, 11, 2)]

def shortRowsWide : List (Nat × Nat × Nat × Nat) := [
  (0b111, 24, 14, 2), (0b110001, 24, 14, 2)]

private theorem shortRows_check : shortRows.all rowOK = true := by decide +kernel
private theorem shortRowsWide_check : shortRowsWide.all rowOK = true := by decide +kernel

/-- Every tail that passes `rowOK`, with its bound. -/
def blockRows : List (Nat × Nat × Nat × Nat) := shortRows ++ shortRowsWide ++ eightRows

theorem blockRows_check : blockRows.all rowOK = true := by
  rw [blockRows, List.all_append, List.all_append, shortRows_check, shortRowsWide_check, eightRows_check]; rfl

/-- The other tails, which have strip trees. -/
def blockTrees : List (List Bool × Nat) := treeTails ++ [
  ([true, false, true, false, true], 24),
  ([true, true, false, true, true, false, false, true], 9)]

/-- All black-ended tails of at most eight cells, with a bound for white runs of different lengths. -/
def blockBounds : List (List Bool × Nat) := blockRows.map (fun q => (ofDigits q.1, q.2.1)) ++ blockTrees

/-- **White runs of different lengths, for every black-ended tail of at most eight cells.** -/
theorem excluded_blocks_bounds (q : List Bool × Nat) (hq : q ∈ blockBounds) (rs : List Nat) (hne : rs ≠ [])
    (hrs : ∀ r, r ∈ rs → q.2 ≤ r) : Excluded30 (blocks q.1 rs) := by
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have h := List.all_eq_true.mp blockRows_check p hp
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact excluded_blocks_of_fparam h.1.2 h.1.1 h.2 rs hne hrs
  · rcases List.mem_append.mp hq with hq | hq
    · exact (excluded_blocks_trees q hq rs hne hrs).rule30
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact (excluded_blocks_10101 rs hne hrs).rule30
      · exact (excluded_blocks_11011001 rs hne hrs).rule30

private theorem blockBounds_check : ((List.range 9).flatMap Rule30Jen.allLists).all (fun u =>
    u.all (! ·) || (blockBounds.any (fun q => q.1 == trimFalse u && decide (q.2 ≤ 33)) &&
      (List.range 9).any fun a => (List.range 9).any fun b =>
        u == List.replicate a false ++ trimFalse u ++ List.replicate b false)) = true := by
  decide +kernel

private theorem blocks_trim (a b : Nat) (v : List Bool) : ∀ rs : List Nat,
    List.replicate b false ++ blocks (List.replicate a false ++ v ++ List.replicate b false) rs =
      blocks v (rs.map fun r => b + (r + a)) ++ List.replicate b false
  | [] => by simp [blocks]
  | r :: rs => by
    have ih := blocks_trim a b v rs
    simp only [blocks, List.flatMap_cons, List.map_cons, padded] at ih ⊢
    rw [← List.replicate_append_replicate (n := b), ← List.replicate_append_replicate (n := r)]
    simp only [List.append_assoc] at ih ⊢
    rw [ih]

private theorem blocks_end (w : List Bool) (b : Nat) : ∀ rs : List Nat, rs ≠ [] →
    ∃ z, blocks (w ++ List.replicate b false) rs = z ++ List.replicate b false
  | [], h => absurd rfl h
  | [r], _ => ⟨List.replicate r false ++ w, by simp [blocks, padded]⟩
  | r :: s :: rs, _ => by
    obtain ⟨z, hz⟩ := blocks_end w b (s :: rs) (by simp)
    exact ⟨padded r (w ++ List.replicate b false) ++ z, by
      rw [blocks, List.flatMap_cons, List.append_assoc, ← hz]; rfl⟩

private theorem blocks_white (n : Nat) : ∀ rs : List Nat,
    ∃ m, blocks (List.replicate n false) rs = List.replicate m false ∧ ∀ r, r ∈ rs → r ≤ m
  | [] => ⟨0, rfl, by simp⟩
  | r :: rs => by
    obtain ⟨m, h1, h2⟩ := blocks_white n rs
    refine ⟨r + n + m, ?_, fun q hq => ?_⟩
    · rw [blocks, List.flatMap_cons, padded, List.replicate_append_replicate]
      change _ ++ blocks _ rs = _
      rw [h1, List.replicate_append_replicate]
    · rcases List.mem_cons.1 hq with rfl | hq
      · omega
      · have := h2 q hq; omega

/-- **Every tail of at most eight cells, white runs of different lengths.** A repeating list of blocks `0^r u` with
`|u| ≤ 8` is excluded if every white run `r` is at least `33`, in every column of every row with a leftmost black cell. -/
theorem no_eight_tail_blocks (u : List Bool) (h8 : u.length ≤ 8) (rs : List Nat) (hne : rs ≠ [])
    (hrs : ∀ r, r ∈ rs → 33 ≤ r) : Excluded30 (blocks u rs) := by
  have hmem : u ∈ (List.range 9).flatMap Rule30Jen.allLists := List.mem_flatMap.mpr
    ⟨u.length, List.mem_range.mpr (by omega), Rule30Jen.mem_allLists u⟩
  have hc := List.all_eq_true.mp blockBounds_check u hmem
  intro x lo hlo hzero j hword
  by_cases hall : u.all (! ·) = true
  · have hu : u = List.replicate u.length false := List.eq_replicate_iff.2 ⟨rfl, fun b hb => by
      have := List.all_eq_true.mp hall b hb
      cases b <;> simp_all⟩
    obtain ⟨m, h1, h2⟩ := blocks_white u.length rs
    rw [← hu] at h1
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs hne
    have := hrs r hr
    have := h2 r hr
    rw [h1] at hword
    exact no_short_tail_leftFinite_17 hlo hzero j [] (by simp) m (by omega) (by simpa using hword)
  · simp only [hall, Bool.false_or, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨q, hq, hqv, hq33⟩, a, _, b, _, heq⟩ := hc
    generalize trimFalse u = v at hqv heq
    subst hqv
    obtain ⟨z, hz⟩ := blocks_end (List.replicate a false ++ q.1) b rs hne
    have ht := blocks_trim a b q.1 rs
    rw [hz, ← List.append_assoc] at ht
    have hY := List.append_cancel_right ht
    rw [heq, hz] at hword
    have h := excluded_blocks_bounds q hq (rs.map fun r => b + (r + a)) (by simpa using hne) (fun r hr => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      have := hrs s hs; omega)
    rw [← hY] at h
    refine h hlo hzero j (Rule30WordRotation.eventuallyWord_swap ?_ hword)
    rw [← hz]
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := hrs r (by simp)
    simp only [blocks, padded, List.flatMap_cons, List.length_append, List.length_replicate]; omega

/-- **Every tail of at most eight cells** after a white run of at least 33 ticks, in every column of
every configuration with a leftmost black cell. The bound 33 comes from `1100001` alone. -/
theorem no_eight_tail_leftFinite_33 {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (j : Int)
    (u : List Bool) (hu : u.length ≤ 8) (r : Nat) (hr : 33 ≤ r) :
    ¬ Rule30FiniteStrips.EventuallyWord x j (List.replicate r false ++ u) := by
  have h := no_eight_tail_blocks u hu [r] (by simp) (by simpa using hr) hlo hzero j
  simp only [blocks, padded, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  exact h

end VariedRuns

end Ruliology.CellularAutomata.Rule30PaddedWords
