module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30HorizontalWords
public import Ruliology.CellularAutomata.Rule30TerminalHearing
public import Ruliology.CellularAutomata.Rule30PhaseCensus
public import Ruliology.CellularAutomata.Rule30SevenCellChannel

/-!
# Parametric Eastern Channel Bounds, Eventual Positive Temporal Entropy, and the All-Width Eastern Strip Hierarchy

This module develops two families of results for Rule 30 in core Lean 4.35.0, using `decide +kernel`
only for the two integer gap inequalities `63 ^ 8 < 4 * 53 ^ 8` and `63 ^ 1600 < 2 ^ 399 * 53 ^ 1600`:

1. Parametric eventual-cover positive temporal entropy and polynomial-complexity exclusion.
   `GenuineChannelBound C p q` packages a uniform candidate bound `C * (p / q) ^ |c|` on masked
   eastern words `c || col1` across all full-line Rule 30 histories matching a center word `c`,
   instantiated from the five-cell (`9 * (39/32)^n`, `Rule30Certificates.HorizontalDiversityFive`)
   and seven-cell (`24 * (63/53)^n`, `Rule30SevenCellChannel`) bounds.
   `horizontal_from_eventual_clocks` adapts the `Classical.epsilon` row decoder of
   `Rule30HorizontalDiversity` (`Rule30HorizontalWords`) and `Rule30Certificates.PhaseCensusVocabulary`
   (via `Rule30MaskedJen.determine`) to extend `Rule30PhaseCensus.horizontal_from_clocks` to any
   `GenuineChannelBound C p q` and any eventual cover (`∀ t, T ≤ t → clock t (w + 1) ∈ words`),
   and `eventual_cover_of_channel_and_pairDensity` combines it with `Rule30TerminalHearing.PairDensity a b`
   (using `Rule30TerminalHearing.vocabulary_at_density` and `Rule30TerminalCensus`) to prove
   `(4 ^ a * q ^ b) ^ k ≤ words.length ^ b * (p ^ b) ^ k` for every block length `k > 0` and every
   transient cutoff `T`. Together with an elementary binomial polynomial-versus-exponential bound,
   `no_eventual_polynomial_complexity_of_channel` excludes `O(k ^ d)` eventual temporal subword
   complexity for every `D, d : Nat`, recovering `Rule30Prize.Problem1` at `d = 0`
   (`problem1_of_channel_and_pairDensity`, alongside the six-cell bridge
   `Rule30HearingSixAndBarriers.problem1_of_six_cell_pairs`) and excluding eventual Sturmian
   complexity at `d = 1`.
   Instantiating at `(24, 63, 53)` gives `one_in_eight_eventual_every_length`,
   `one_in_eight_dyadic_gap` (`63 ^ 1600 < 2 ^ 399 * 53 ^ 1600`),
   `one_in_eight_no_eventual_polynomial_complexity`, and `one_in_eight_not_eventually_sturmian`
   under `PairDensity 1 8`, and instantiating at `(9, 39, 32)` upgrades
   `Rule30PhaseCensus.one_in_seven_every_length` to eventual covers and polynomial-complexity exclusion.

2. The all-width eastern strip observer hierarchy, lookahead invariance, and exact zero-run rigidity.
   For every width `K : Nat`, `stripEvol K` models the width-`K` eastern strip driven on the west
   by a center word and on the east by an arbitrary boundary stream. `EasternStripObs K c m` is
   sound for `GenuineEasternObs c m` (`easternStripObs_of_genuine`), antitone in `K`
   (`easternStripObs_anti`), submultiplicative under concatenation (`easternStripObs_append_split`,
   `genuineEasternObs_append_split`), and invariant under arbitrary future center lookahead
   (`easternStripObs_lookahead_invariant`, `genuineEasternObs_lookahead_invariant`, using
   `Rule30Realization.realize`). At `K = 0`, `easternStripObs_zero_width` gives the full `2 ^ n`
   mask on `0^n`; for every `K ≥ 1`, `easternStripObs_replicate_false` and
   `genuineEasternObs_replicate_false` prove that the entire hierarchy collapses at `K = 1` to the
   exact `n + 1`-element monotone list `zeroRunWords n` (comparing with the `n + 1` automaton count
   on `0^n` in `Rule30MaskedForkRate.words` and
   `Rule30PeriodicClockFork.words_nodup_and_double_black_renewal` /
   `words_multiPulse_exact_and_metallic`, this module adds full-line
   realizability, the `EasternStripObs` width hierarchy, `eventual_cover_of_channel_and_pairDensity`,
   and `no_eventual_polynomial_complexity_of_channel`).

`PairDensity 1 8`, `PairDensity 1 7`, and Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EasternChannelAndEntropy

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30MaskedJen Rule30TerminalCensus
open Rule30HorizontalDiversity Rule30TerminalHearing Rule30PhaseCensus

/-! ### Section 1: Parametric Eventual-Cover Positive Entropy and Polynomial-Complexity Exclusion -/

/-- A uniform conditional bound `C * (p / q) ^ |c|` on the masked eastern observations
`evol x k 0 || evol x k 1` shared by all full-line Rule 30 evolutions matching center word `c`. -/
def GenuineChannelBound (C p q : Nat) : Prop :=
  ∀ c : List Bool,
    ∃ candidates : List (List Bool),
      candidates.length * q ^ c.length ≤ C * p ^ c.length ∧
      ∀ (x : Int → Bool) (t : Nat),
        Rule30SevenCellChannel.segment (fun k => evol x k 0) t c.length = c →
        Rule30SevenCellChannel.segment (fun k => evol x k 0 || evol x k 1) t c.length ∈ candidates

private theorem seg_eq_hd (f : Nat → Bool) (t n : Nat) :
    Rule30SevenCellChannel.segment f t n =
      Rule30Certificates.HorizontalDiversity.segment f t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [Rule30SevenCellChannel.segment, Rule30Certificates.HorizontalDiversity.segment, ih]

/-- Five-cell channel bound `9 * (39 / 32) ^ |c|` packaged as `GenuineChannelBound`. -/
theorem five_cell_genuine_channel_bound : GenuineChannelBound 9 39 32 := by
  intro c
  obtain ⟨candidates, hlen, hmem⟩ :=
    Rule30Certificates.HorizontalDiversityFive.genuine_channel_bound c
  refine ⟨candidates, hlen, fun x t hc => ?_⟩
  rw [seg_eq_hd] at hc ⊢
  exact hmem x t hc

/-- Seven-cell channel bound `24 * (63 / 53) ^ |c|` packaged as `GenuineChannelBound`. -/
theorem seven_cell_genuine_channel_bound : GenuineChannelBound 24 63 53 :=
  Rule30SevenCellChannel.genuine_channel_bound

private def obsSeg (t n : Nat) : List Bool :=
  Rule30SevenCellChannel.segment (orCol 0) t n

private theorem seg7_length (f : Nat → Bool) (t n : Nat) :
    (Rule30SevenCellChannel.segment f t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [Rule30SevenCellChannel.segment, ih]

private theorem seg7_add (f : Nat → Bool) (t m n : Nat) :
    Rule30SevenCellChannel.segment f t (m + n) =
      Rule30SevenCellChannel.segment f t m ++ Rule30SevenCellChannel.segment f (t + m) n := by
  induction m generalizing t with
  | zero => simp [Rule30SevenCellChannel.segment]
  | succ m ih =>
    simpa only [Nat.succ_add, Rule30SevenCellChannel.segment, List.cons_append, List.cons.injEq,
      true_and, show t + 1 + m = t + (m + 1) by omega] using
      congrArg (f t :: ·) (ih (t + 1))

private theorem seg7_take_le (f : Nat → Bool) (t n k : Nat) (h : n ≤ k) :
    (Rule30SevenCellChannel.segment f t k).take n = Rule30SevenCellChannel.segment f t n := by
  induction n generalizing t k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [Rule30SevenCellChannel.segment, ih (t + 1) k (by omega)]

private theorem seg7_at {f : Nat → Bool} {a b n : Nat}
    (h : Rule30SevenCellChannel.segment f a n = Rule30SevenCellChannel.segment f b n)
    (j : Nat) (hj : j < n) : f (a + j) = f (b + j) := by
  induction n generalizing a b j with
  | zero => omega
  | succ n ih =>
    have hh := List.cons.inj h
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      simpa only [show a + (j + 1) = a + 1 + j by omega,
        show b + (j + 1) = b + 1 + j by omega] using ih hh.2 j (by omega)

private theorem clock_eq_seg7 (t n : Nat) :
    Rule30PhaseCensus.clock t n = Rule30SevenCellChannel.segment (fun k => cell k 0) t n :=
  (seg_eq_hd (fun k => cell k 0) t n).symm

-- Adapted from `decode` in `Rule30HorizontalWords` and `Rule30Certificates.PhaseCensusVocabulary`.
private noncomputable def decodeRow (w : Nat) (c m : List Bool) : List Bool :=
  row w (Classical.epsilon (fun t => Rule30PhaseCensus.clock t (w + 1) = c ∧ obsSeg t w = m))

private theorem decodeRow_eq (w t : Nat) :
    decodeRow w (Rule30PhaseCensus.clock t (w + 1)) (obsSeg t w) = row w t := by
  let u := Classical.epsilon (fun b =>
    Rule30PhaseCensus.clock b (w + 1) = Rule30PhaseCensus.clock t (w + 1) ∧
    obsSeg b w = obsSeg t w)
  have hw : ∃ b, Rule30PhaseCensus.clock b (w + 1) = Rule30PhaseCensus.clock t (w + 1) ∧
      obsSeg b w = obsSeg t w := ⟨t, rfl, rfl⟩
  have hspec : Rule30PhaseCensus.clock u (w + 1) = Rule30PhaseCensus.clock t (w + 1) ∧
      obsSeg u w = obsSeg t w :=
    Classical.epsilon_spec hw
  have hc : Rule30SevenCellChannel.segment (fun k => cell k 0) u (w + 1) =
      Rule30SevenCellChannel.segment (fun k => cell k 0) t (w + 1) := by
    simpa only [clock_eq_seg7] using hspec.1
  apply List.map_congr_left
  intro k hk
  have hdet := (determine (i := 0) w
    (fun i hi => seg7_at hc i (by omega))
    (fun i hi => seg7_at hspec.2 i hi)
    k 0 (by have := List.mem_range.mp hk; omega)).1
  simpa [u, decodeRow] using hdet

private noncomputable def channelFibre {C p q : Nat} (hchan : GenuineChannelBound C p q)
    (w : Nat) (c : List Bool) : List (List Bool) :=
  (Classical.choose (hchan (c.take w))).map (decodeRow w c)

private theorem channelFibre_length {C p q : Nat} (hq : 0 < q) (hchan : GenuineChannelBound C p q)
    (w : Nat) (c : List Bool) (hw : w ≤ c.length) :
    (channelFibre hchan w c).length ≤ C * p ^ w / q ^ w := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hq)).mpr
  have hlen : (c.take w).length = w := by simp [Nat.min_eq_left hw]
  simpa only [channelFibre, List.length_map, hlen] using (Classical.choose_spec (hchan (c.take w))).1

private theorem mem_channelFibre {C p q : Nat} (hchan : GenuineChannelBound C p q)
    (w t : Nat) : row w t ∈ channelFibre hchan w (Rule30PhaseCensus.clock t (w + 1)) := by
  have htake : (Rule30PhaseCensus.clock t (w + 1)).take w =
      Rule30SevenCellChannel.segment (fun k => evol seed k 0) t w := by
    rw [clock_eq_seg7, seg7_take_le _ _ _ _ (Nat.le_succ w)]
    have hfun : (fun k => evol seed k 0) = (fun k => cell k 0) := by
      funext k; exact evol_seed k 0
    rw [hfun]
  have hlen : ((Rule30PhaseCensus.clock t (w + 1)).take w).length = w := by
    rw [htake, seg7_length]
  have hobs : obsSeg t w ∈ Classical.choose (hchan ((Rule30PhaseCensus.clock t (w + 1)).take w)) := by
    have hmem := (Classical.choose_spec (hchan ((Rule30PhaseCensus.clock t (w + 1)).take w))).2
      seed t (by rw [hlen]; exact htake.symm)
    have hfun : (fun k => evol seed k 0 || evol seed k 1) = orCol 0 := by
      funext k
      simp only [orCol, Int.zero_add, evol_seed]
    simpa only [obsSeg, hlen, hfun] using hmem
  exact List.mem_map.mpr ⟨obsSeg t w, hobs, decodeRow_eq w t⟩

private theorem flatMap_fibre_length {C p q : Nat} (hq : 0 < q) (hchan : GenuineChannelBound C p q)
    (w : Nat) (words : List (List Bool)) (hsize : ∀ c ∈ words, w ≤ c.length) :
    (words.flatMap (channelFibre hchan w)).length ≤ words.length * (C * p ^ w / q ^ w) := by
  induction words with
  | nil => simp
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [Nat.succ_mul]
    exact Nat.le_trans
      (Nat.add_le_add (channelFibre_length hq hchan w c (hsize c (by simp)))
        (ih (fun z hz => hsize z (by simp [hz]))))
      (Nat.le_of_eq (Nat.add_comm _ _))

/-- Parametric eventual-cover bound on the single-seed horizontal vocabulary `H w`: any list
covering all center words `clock t (w + 1)` from time `T` onward bounds `H w` via any
`GenuineChannelBound C p q`. -/
theorem horizontal_from_eventual_clocks {C p q : Nat} (hq : 0 < q)
    (hchan : GenuineChannelBound C p q) (w T : Nat) (words : List (List Bool))
    (hsize : ∀ c ∈ words, c.length = w + 1)
    (hcover : ∀ t, T ≤ t → Rule30PhaseCensus.clock t (w + 1) ∈ words) :
    Rule30HorizontalDiversity.H w ≤ T + words.length * (C * p ^ w / q ^ w) := by
  let front := (List.range T).map (row w)
  let tail := words.flatMap (channelFibre hchan w)
  have hcov : ∀ t, row w t ∈ front ++ tail := by
    intro t
    by_cases ht : t < T
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hcover t (by omega), ?_⟩)
      exact mem_channelFibre hchan w t
  have hlen : (front ++ tail).length ≤ T + words.length * (C * p ^ w / q ^ w) := by
    simp only [front, tail, List.length_append, List.length_map, List.length_range]
    exact Nat.add_le_add_left
      (flatMap_fibre_length hq hchan w words (fun c hc => by have := hsize c hc; omega)) T
  exact Nat.le_trans (count_le_cover hcov) hlen

/-- Cofinal eventual-cover lower bound: under `GenuineChannelBound C p q` and `PairDensity a b`,
arbitrarily large widths `s` force `(4 ^ a * q ^ b) ^ s ≤ (T + C * words.length) ^ b * (p ^ b) ^ s`
for every eventual cover of `clock t (s + 1)` from any cutoff `T`. -/
theorem eventual_temporal_growth_of_channel {C p q a b : Nat}
    (hq : 0 < q) (hpq : q ≤ p) (hchan : GenuineChannelBound C p q)
    (hab : Rule30TerminalHearing.PairDensity a b) (L : Nat) :
    ∃ s ≥ L, ∀ (T : Nat) (words : List (List Bool)),
      (∀ c ∈ words, c.length = s + 1) →
      (∀ t, T ≤ t → Rule30PhaseCensus.clock t (s + 1) ∈ words) →
      (4 ^ a * q ^ b) ^ s ≤ (T + C * words.length) ^ b * (p ^ b) ^ s := by
  obtain ⟨s, hs, N, hN, c, hm⟩ := hab L
  refine ⟨s, hs, fun T words hsize hcover => ?_⟩
  have hgain : (4 ^ a) ^ s ≤ (H s) ^ b := Rule30TerminalHearing.vocabulary_at_density c hN hm
  have hcap := horizontal_from_eventual_clocks hq hchan s T words hsize hcover
  have hH : H s * q ^ s ≤ (T + C * words.length) * p ^ s := calc
    H s * q ^ s ≤ (T + words.length * (C * p ^ s / q ^ s)) * q ^ s :=
      Nat.mul_le_mul_right _ hcap
    _ = T * q ^ s + words.length * ((C * p ^ s / q ^ s) * q ^ s) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    _ ≤ T * p ^ s + words.length * (C * p ^ s) :=
      Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq s))
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    _ = (T + C * words.length) * p ^ s := by rw [Nat.add_mul]; ac_rfl
  calc
    (4 ^ a * q ^ b) ^ s = (4 ^ a) ^ s * (q ^ s) ^ b := by
      rw [Nat.mul_pow, Nat.pow_right_comm q b s]
    _ ≤ (H s) ^ b * (q ^ s) ^ b := Nat.mul_le_mul_right _ hgain
    _ = (H s * q ^ s) ^ b := (Nat.mul_pow ..).symm
    _ ≤ ((T + C * words.length) * p ^ s) ^ b := Nat.pow_le_pow_left hH b
    _ = (T + C * words.length) ^ b * (p ^ b) ^ s := by
      rw [Nat.mul_pow, Nat.pow_right_comm p s b]

private def blockCat (words : List (List Bool)) : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => words.flatMap (fun u => (blockCat words n).map (u ++ ·))

private theorem blockCat_length (words : List (List Bool)) (n : Nat) :
    (blockCat words n).length = words.length ^ n := by
  have constSum (L : List (List Bool)) (v : Nat) :
      (L.map (fun _ => v)).sum = L.length * v := by
    induction L with
    | nil => simp
    | cons _ tail ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  induction n with
  | zero => simp [blockCat]
  | succ n ih =>
    rw [blockCat, List.length_flatMap]
    simp [ih, Nat.pow_succ, Nat.mul_comm, constSum]

private theorem blockCat_mem_eventual (words : List (List Bool)) (k T : Nat)
    (hcover : ∀ t, T ≤ t → Rule30PhaseCensus.clock t k ∈ words) :
    ∀ r t, T ≤ t → Rule30PhaseCensus.clock t (k * r) ∈ blockCat words r
  | 0, t, _ => by simp [Rule30PhaseCensus.clock, Rule30Certificates.HorizontalDiversity.segment, blockCat]
  | r + 1, t, ht => by
    rw [Nat.mul_succ, Nat.add_comm (k * r) k]
    refine List.mem_flatMap.mpr ⟨Rule30PhaseCensus.clock t k, hcover t ht, List.mem_map.mpr
      ⟨Rule30PhaseCensus.clock (t + k) (k * r),
        blockCat_mem_eventual words k T hcover r (t + k) (by omega), ?_⟩⟩
    rw [clock_eq_seg7, clock_eq_seg7, clock_eq_seg7, seg7_add]

private theorem expand_eventual_cover {k n m T : Nat} (hn : n ≤ k * m)
    (words : List (List Bool)) (hcover : ∀ t, T ≤ t → Rule30PhaseCensus.clock t k ∈ words) :
    ∃ out : List (List Bool), out.length ≤ words.length ^ m ∧
      (∀ c ∈ out, c.length = n) ∧
      ∀ t, T ≤ t → Rule30PhaseCensus.clock t n ∈ out := by
  let out := ((blockCat words m).map (List.take n)).filter (fun x => x.length == n)
  refine ⟨out, ?_, ?_, ?_⟩
  · simpa [out, blockCat_length] using
      List.length_filter_le (fun x : List Bool => x.length == n)
        ((blockCat words m).map (List.take n))
  · intro c hc
    exact beq_iff_eq.mp (List.mem_filter.mp hc).2
  · intro t ht
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨Rule30PhaseCensus.clock t (k * m),
      blockCat_mem_eventual words k T hcover m t ht, ?_⟩, ?_⟩
    · rw [clock_eq_seg7, clock_eq_seg7, seg7_take_le _ _ _ _ hn]
    · rw [clock_eq_seg7, seg7_length]; simp

private theorem exp_gap (u v K : Nat) (hu : 0 < u) (huv : u < v) :
    ∃ L, ∀ s ≥ L, K * u ^ s < v ^ s := by
  have hlin (s : Nat) : (s + u) * u ^ s ≤ u * v ^ s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hstep : (s + 1 + u) * u ≤ (u + 1) * (s + u) := calc
        (s + 1 + u) * u = (s + u) * u + u := by
          rw [show s + 1 + u = (s + u) + 1 by omega, Nat.add_mul, Nat.one_mul]
        _ ≤ (s + u) * u + (s + u) := Nat.add_le_add_left (by omega) _
        _ = (u + 1) * (s + u) := by rw [Nat.add_mul u 1 (s + u), Nat.one_mul, Nat.mul_comm u (s + u)]
      calc
        (s + 1 + u) * u ^ (s + 1) = ((s + 1 + u) * u) * u ^ s := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ ((u + 1) * (s + u)) * u ^ s := Nat.mul_le_mul_right _ hstep
        _ = (u + 1) * ((s + u) * u ^ s) := Nat.mul_assoc ..
        _ ≤ v * (u * v ^ s) := Nat.mul_le_mul (by omega) ih
        _ = u * v ^ (s + 1) := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨u * K + 1, fun s hs => ?_⟩
  apply Nat.lt_of_not_ge
  intro hlow
  have hcmp := Nat.le_trans (hlin s) (Nat.mul_le_mul_left u hlow)
  rw [← Nat.mul_assoc] at hcmp
  exact Nat.not_lt_of_ge hcmp (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hu))

/-- Main parametric eventual-cover theorem: for any `GenuineChannelBound C p q` (`0 < q ≤ p`)
and `PairDensity a b` (`0 < b`), every eventual cover `words` of `clock t k` from any cutoff `T`
satisfies `(4 ^ a * q ^ b) ^ k ≤ words.length ^ b * (p ^ b) ^ k`, with both `T` and `C`
eliminated by submultiplicativity. -/
theorem eventual_cover_of_channel_and_pairDensity {C p q a b : Nat}
    (hq : 0 < q) (hpq : q ≤ p) (_hb : 0 < b)
    (hchan : GenuineChannelBound C p q)
    (hab : Rule30TerminalHearing.PairDensity a b)
    (k T : Nat) (hk : 0 < k) (words : List (List Bool))
    (hcover : ∀ t, T ≤ t → Rule30PhaseCensus.clock t k ∈ words) :
    (4 ^ a * q ^ b) ^ k ≤ words.length ^ b * (p ^ b) ^ k := by
  let A := 4 ^ a * q ^ b
  let B := p ^ b
  let V := words.length
  have hV : 0 < V := List.length_pos_of_mem (hcover T (Nat.le_refl T))
  have hB : 0 < B := Nat.pow_pos (by omega : 0 < p)
  change A ^ k ≤ V ^ b * B ^ k
  apply Nat.le_of_not_lt
  intro hsmall
  obtain ⟨L, hL⟩ := exp_gap (V ^ b * B ^ k) (A ^ k) ((T + C) ^ (b * k) * (V ^ b) ^ (k + 1))
    (Nat.mul_pos (Nat.pow_pos hV) (Nat.pow_pos hB)) hsmall
  obtain ⟨s, hs, hcofinal⟩ := eventual_temporal_growth_of_channel hq hpq hchan hab L
  let m := (s + 1) / k + 1
  have hmod := Nat.mod_add_div (s + 1) k
  have hm : s + 1 ≤ k * m := by
    dsimp [m]; rw [Nat.mul_succ]; have := Nat.mod_lt (s + 1) hk; omega
  have hupper : k * m ≤ s + (k + 1) := by dsimp [m]; rw [Nat.mul_succ]; omega
  obtain ⟨out, hsz, hsizes, hall⟩ := expand_eventual_cover hm words hcover
  have hVm : 1 ≤ V ^ m := Nat.pow_pos hV
  have hTC : T + C * out.length ≤ (T + C) * V ^ m := calc
    T + C * out.length ≤ T * V ^ m + C * V ^ m :=
      Nat.add_le_add (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left T hVm)
        (Nat.mul_le_mul_left C hsz)
    _ = (T + C) * V ^ m := (Nat.add_mul T C (V ^ m)).symm
  have hbnd : A ^ s ≤ ((T + C) * V ^ m) ^ b * B ^ s :=
    Nat.le_trans (hcofinal T out hsizes hall)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hTC b))
  have hee : (V ^ m) ^ (b * k) ≤ (V ^ b) ^ (s + (k + 1)) := calc
    (V ^ m) ^ (b * k) = (V ^ b) ^ (k * m) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
    _ ≤ (V ^ b) ^ (s + (k + 1)) := Nat.pow_le_pow_right (Nat.pow_pos hV) hupper
  have himpossible :
      (A ^ k) ^ s ≤ ((T + C) ^ (b * k) * (V ^ b) ^ (k + 1)) * (V ^ b * B ^ k) ^ s := calc
    (A ^ k) ^ s = (A ^ s) ^ k := Nat.pow_right_comm ..
    _ ≤ (((T + C) * V ^ m) ^ b * B ^ s) ^ k := Nat.pow_le_pow_left hbnd k
    _ = (T + C) ^ (b * k) * (V ^ m) ^ (b * k) * (B ^ k) ^ s := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (T + C), ← Nat.pow_mul (V ^ m),
        Nat.pow_right_comm B]
    _ ≤ (T + C) ^ (b * k) * (V ^ b) ^ (s + (k + 1)) * (B ^ k) ^ s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hee)
    _ = ((T + C) ^ (b * k) * (V ^ b) ^ (k + 1)) * (V ^ b * B ^ k) ^ s := by
      rw [Nat.pow_add, Nat.mul_pow]; ac_rfl
  exact Nat.not_lt_of_ge himpossible (hL s hs)

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, r + 1 => binom k (r + 1) + binom k r

private theorem binom_mono_left (k r : Nat) : binom k r ≤ binom (k + 1) r := by
  cases r with
  | zero => simp [binom]
  | succ r => simp [binom]

private theorem binom_le_add_left (a b r : Nat) : binom a r ≤ binom (a + b) r := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih => exact Nat.le_trans ih (binom_mono_left (a + b) r)

private theorem binom_add_ge_mul (a b r : Nat) : binom a r * b ≤ binom (a + b) (r + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, show a + (b + 1) = (a + b) + 1 by omega, binom]
    exact Nat.add_le_add ih (binom_le_add_left a b r)

private theorem pow_le_binom_mul (M : Nat) : ∀ r : Nat, M ^ r ≤ binom (r * M) r
  | 0 => by simp [binom]
  | r + 1 => by
    rw [Nat.pow_succ, Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right M (pow_le_binom_mul M r))
      (binom_add_ge_mul (r * M) M r)

private theorem binom_mul_pow_le (u : Nat) :
    ∀ (k r : Nat), binom k r * u ^ k ≤ u ^ r * (u + 1) ^ k
  | 0, 0 => by simp [binom]
  | 0, r + 1 => by simp [binom]
  | k + 1, 0 => by
    simp only [binom, Nat.one_mul, Nat.pow_zero]
    exact Nat.pow_le_pow_left (Nat.le_succ u) (k + 1)
  | k + 1, r + 1 => by
    have ih1 := binom_mul_pow_le u k (r + 1)
    have ih2 := binom_mul_pow_le u k r
    calc
      binom (k + 1) (r + 1) * u ^ (k + 1)
        = (binom k (r + 1) * u ^ k) * u + u * (binom k r * u ^ k) := by
          rw [binom, Nat.add_mul, Nat.pow_succ]; ac_rfl
      _ ≤ (u ^ (r + 1) * (u + 1) ^ k) * u + u * (u ^ r * (u + 1) ^ k) :=
          Nat.add_le_add (Nat.mul_le_mul_right u ih1) (Nat.mul_le_mul_left u ih2)
      _ = u ^ (r + 1) * (u + 1) ^ k * u + u ^ (r + 1) * (u + 1) ^ k * 1 := by
          rw [Nat.pow_succ u r, Nat.mul_one]
          congr 1; ac_rfl
      _ = u ^ (r + 1) * (u + 1) ^ (k + 1) := by
          rw [← Nat.mul_add, Nat.pow_succ (u + 1) k]; ac_rfl

private theorem poly_lt_exp (u v C m : Nat) (hu : 0 < u) (huv : u < v) :
    ∃ k > 0, C * k ^ m * u ^ k < v ^ k := by
  let r := m + 1
  let M := C * r ^ m * u ^ r + 1
  let k := r * M
  have hr : 0 < r := Nat.succ_pos m
  have hM : 0 < M := Nat.succ_pos _
  have hk : 0 < k := Nat.mul_pos hr hM
  have hstep1 : u ^ r * (C * k ^ m) < M ^ r := by
    have hlt : C * r ^ m * u ^ r < M := Nat.lt_succ_self _
    have hmul := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos hM (n := m))
    calc
      u ^ r * (C * k ^ m) = (C * r ^ m * u ^ r) * M ^ m := by
        dsimp [k]; rw [Nat.mul_pow]; ac_rfl
      _ < M * M ^ m := hmul
      _ = M ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
  have hstep2 : M ^ r * u ^ k ≤ u ^ r * v ^ k := calc
    M ^ r * u ^ k ≤ binom k r * u ^ k := Nat.mul_le_mul_right _ (pow_le_binom_mul M r)
    _ ≤ u ^ r * (u + 1) ^ k := binom_mul_pow_le u k r
    _ ≤ u ^ r * v ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : u + 1 ≤ v) k)
  have hstrict : u ^ r * (C * k ^ m * u ^ k) < u ^ r * v ^ k := calc
    u ^ r * (C * k ^ m * u ^ k) = (u ^ r * (C * k ^ m)) * u ^ k := (Nat.mul_assoc ..).symm
    _ < M ^ r * u ^ k := Nat.mul_lt_mul_of_pos_right hstep1 (Nat.pow_pos hu)
    _ ≤ u ^ r * v ^ k := hstep2
  exact ⟨k, hk, Nat.lt_of_mul_lt_mul_left hstrict⟩

/-- Exclusion of eventual polynomial subword complexity: whenever `p ^ b < 4 ^ a * q ^ b`,
`GenuineChannelBound C p q` and `PairDensity a b` rule out `O(k ^ d)` eventual covers of
`clock t k` for every `D, d : Nat` (allowing the cutoff `T` to depend on `k`). -/
theorem no_eventual_polynomial_complexity_of_channel {C p q a b : Nat}
    (hq : 0 < q) (hpq : q ≤ p) (hb : 0 < b)
    (hchan : GenuineChannelBound C p q) (hgap : p ^ b < 4 ^ a * q ^ b)
    (hab : Rule30TerminalHearing.PairDensity a b) (D d : Nat) :
    ¬ ∀ k, 0 < k → ∃ T : Nat, ∃ words : List (List Bool),
        words.length ≤ D * k ^ d ∧ ∀ t, T ≤ t → Rule30PhaseCensus.clock t k ∈ words := by
  intro hpoly
  obtain ⟨k, hk, hlt⟩ := poly_lt_exp (p ^ b) (4 ^ a * q ^ b) (D ^ b) (d * b)
    (Nat.pow_pos (by omega : 0 < p)) hgap
  obtain ⟨T, words, hlen, hcover⟩ := hpoly k hk
  have hlb := eventual_cover_of_channel_and_pairDensity hq hpq hb hchan hab k T hk words hcover
  have hub : words.length ^ b * (p ^ b) ^ k ≤ D ^ b * k ^ (d * b) * (p ^ b) ^ k := by
    have hpow : words.length ^ b ≤ D ^ b * k ^ (d * b) := by
      calc
        words.length ^ b ≤ (D * k ^ d) ^ b := Nat.pow_le_pow_left hlen b
        _ = D ^ b * k ^ (d * b) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    exact Nat.mul_le_mul_right _ hpow
  exact Nat.not_lt_of_ge (Nat.le_trans hlb hub) hlt

/-- Recovering `Rule30Prize.Problem1` as the `d = 0` case of polynomial-complexity exclusion. -/
theorem problem1_of_channel_and_pairDensity {C p q a b : Nat}
    (hq : 0 < q) (hpq : q ≤ p) (hb : 0 < b)
    (hchan : GenuineChannelBound C p q) (hgap : p ^ b < 4 ^ a * q ^ b)
    (hab : Rule30TerminalHearing.PairDensity a b) : Rule30Prize.Problem1 := by
  rintro ⟨T, P, hP, hper⟩
  refine no_eventual_polynomial_complexity_of_channel hq hpq hb hchan hgap hab P 0 ?_
  intro k _
  let words := (List.range P).map (fun r => Rule30PhaseCensus.clock (T + r) k)
  refine ⟨T, words, by simp [words], fun t ht => ?_⟩
  let r := (t - T) % P
  let m := (t - T) / P
  have hsplit : T + r + m * P = t := by
    have hdiv := Nat.mod_add_div (t - T) P
    dsimp [r, m]
    rw [Nat.mul_comm _ P]
    omega
  refine List.mem_map.mpr ⟨r, List.mem_range.mpr (Nat.mod_lt _ hP), ?_⟩
  rw [clock_eq_seg7, clock_eq_seg7]
  have hseg : ∀ n (a0 : Nat), T ≤ a0 →
      Rule30SevenCellChannel.segment (fun u => cell u 0) (a0 + m * P) n =
      Rule30SevenCellChannel.segment (fun u => cell u 0) a0 n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro a0 ha0
      simp only [Rule30SevenCellChannel.segment, List.cons.injEq]
      refine ⟨Rule30Jen.periodic_mul (f := fun u => cell u 0) hper m a0 ha0, ?_⟩
      simpa only [show a0 + m * P + 1 = a0 + 1 + m * P by omega] using ih (a0 + 1) (by omega)
  simpa only [hsplit] using (hseg k (T + r) (by omega)).symm

/-- Exclusion of eventual Sturmian (`k + 1`) temporal complexity from any channel gap. -/
theorem not_eventually_sturmian_of_channel {C p q a b : Nat}
    (hq : 0 < q) (hpq : q ≤ p) (hb : 0 < b)
    (hchan : GenuineChannelBound C p q) (hgap : p ^ b < 4 ^ a * q ^ b)
    (hab : Rule30TerminalHearing.PairDensity a b) :
    ¬ ∀ k, 0 < k → ∃ T : Nat, ∃ words : List (List Bool),
        words.length ≤ k + 1 ∧ ∀ t, T ≤ t → Rule30PhaseCensus.clock t k ∈ words := by
  intro hst
  refine no_eventual_polynomial_complexity_of_channel hq hpq hb hchan hgap hab 2 1 ?_
  intro k hk
  obtain ⟨T, words, hlen, hcover⟩ := hst k hk
  exact ⟨T, words, by simp only [Nat.pow_one]; omega, hcover⟩

/-- Exact integer entropy margin for the seven-cell `63 / 53` bound at `PairDensity 1 8`. -/
theorem one_in_eight_entropy_margin : 63 ^ 8 < 4 * 53 ^ 8 := by decide +kernel

/-- Explicit rational lower bound `1 / 1600` bits per tick on the entropy gap `1/4 - log₂(63/53)`
(`63 ^ 1600 < 2 ^ 399 * 53 ^ 1600`). -/
theorem one_in_eight_dyadic_gap : 63 ^ 1600 < (2 : Nat) ^ 399 * 53 ^ 1600 := by decide +kernel

/-- Under `PairDensity 1 8`, every eventual cover of `clock t k` from any cutoff `T` satisfies
`(4 * 53 ^ 8) ^ k ≤ words.length ^ 8 * (63 ^ 8) ^ k`. -/
theorem one_in_eight_eventual_every_length (hab : Rule30TerminalHearing.PairDensity 1 8)
    (k T : Nat) (hk : 0 < k) (words : List (List Bool))
    (hcover : ∀ t, T ≤ t → Rule30PhaseCensus.clock t k ∈ words) :
    (4 * 53 ^ 8) ^ k ≤ words.length ^ 8 * (63 ^ 8) ^ k := by
  simpa only [Nat.pow_one] using
    eventual_cover_of_channel_and_pairDensity (C := 24) (p := 63) (q := 53) (a := 1) (b := 8)
      (by decide) (by decide) (by decide) seven_cell_genuine_channel_bound hab k T hk words hcover

/-- Under `PairDensity 1 8`, the center column has no eventual polynomial subword complexity cover
of any degree `d`. -/
theorem one_in_eight_no_eventual_polynomial_complexity
    (hab : Rule30TerminalHearing.PairDensity 1 8) (D d : Nat) :
    ¬ ∀ k, 0 < k → ∃ T : Nat, ∃ words : List (List Bool),
        words.length ≤ D * k ^ d ∧ ∀ t, T ≤ t → Rule30PhaseCensus.clock t k ∈ words :=
  no_eventual_polynomial_complexity_of_channel (C := 24) (p := 63) (q := 53) (a := 1) (b := 8)
    (by decide) (by decide) (by decide) seven_cell_genuine_channel_bound
    (by simpa only [Nat.pow_one] using one_in_eight_entropy_margin) hab D d

/-- Under `PairDensity 1 8`, the center column does not have eventual Sturmian complexity `k + 1`. -/
theorem one_in_eight_not_eventually_sturmian (hab : Rule30TerminalHearing.PairDensity 1 8) :
    ¬ ∀ k, 0 < k → ∃ T : Nat, ∃ words : List (List Bool),
        words.length ≤ k + 1 ∧ ∀ t, T ≤ t → Rule30PhaseCensus.clock t k ∈ words :=
  not_eventually_sturmian_of_channel (C := 24) (p := 63) (q := 53) (a := 1) (b := 8)
    (by decide) (by decide) (by decide) seven_cell_genuine_channel_bound
    (by simpa only [Nat.pow_one] using one_in_eight_entropy_margin) hab

/-- Eventual-cover upgrade of `Rule30PhaseCensus.one_in_seven_every_length`: under `PairDensity 1 7`,
every eventual cover of `clock t k` from any cutoff `T` satisfies
`(4 * 32 ^ 7) ^ k ≤ words.length ^ 7 * (39 ^ 7) ^ k`. -/
theorem one_in_seven_eventual_every_length (hab : Rule30TerminalHearing.PairDensity 1 7)
    (k T : Nat) (hk : 0 < k) (words : List (List Bool))
    (hcover : ∀ t, T ≤ t → Rule30PhaseCensus.clock t k ∈ words) :
    (4 * 32 ^ 7) ^ k ≤ words.length ^ 7 * (39 ^ 7) ^ k := by
  simpa only [Nat.pow_one] using
    eventual_cover_of_channel_and_pairDensity (C := 9) (p := 39) (q := 32) (a := 1) (b := 7)
      (by decide) (by decide) (by decide) five_cell_genuine_channel_bound hab k T hk words hcover

/-- Under `PairDensity 1 7`, the center column has no eventual polynomial subword complexity cover
of any degree `d`. -/
theorem one_in_seven_no_eventual_polynomial_complexity
    (hab : Rule30TerminalHearing.PairDensity 1 7) (D d : Nat) :
    ¬ ∀ k, 0 < k → ∃ T : Nat, ∃ words : List (List Bool),
        words.length ≤ D * k ^ d ∧ ∀ t, T ≤ t → Rule30PhaseCensus.clock t k ∈ words :=
  no_eventual_polynomial_complexity_of_channel (C := 9) (p := 39) (q := 32) (a := 1) (b := 7)
    (by decide) (by decide) (by decide) five_cell_genuine_channel_bound
    (by decide) hab D d

/-! ### Section 2: All-Width Eastern Strip Observer Hierarchy, Lookahead Invariance & Zero-Run Rigidity -/

/-- Width-`K` eastern strip dynamics driven on the west (`j = 0`) by `cExt` and on the east
(`j > K`) by an arbitrary boundary stream `e`, starting from `s₀` on `1 .. K`. -/
def stripEvol (K : Nat) (cExt e s₀ : Nat → Bool) : Nat → Nat → Bool
  | 0, j => if j = 0 then cExt 0 else if j ≤ K then s₀ j else e 0
  | t + 1, j =>
      if j = 0 then cExt (t + 1)
      else if j ≤ K then
        Rule30Jen.rule (stripEvol K cExt e s₀ t (j - 1))
          (stripEvol K cExt e s₀ t j) (stripEvol K cExt e s₀ t (j + 1))
      else e (t + 1)

/-- Masked eastern observations admitted by the width-`K` strip observer for center word `c`. -/
def EasternStripObs (K : Nat) (c m : List Bool) : Prop :=
  m.length = c.length ∧
  ∃ e s₀ : Nat → Bool,
    ∀ i (hi : i < m.length),
      (c.getD i false || stripEvol K (fun t => c.getD t false) e s₀ i 1) = m[i]

/-- Masked eastern observations admitted by the width-`K` strip observer when given a center word
`cFull` carrying future lookahead bits beyond `m.length`. -/
def EasternStripObsLookahead (K : Nat) (cFull m : List Bool) : Prop :=
  m.length ≤ cFull.length ∧
  ∃ e s₀ : Nat → Bool,
    ∀ i (hi : i < m.length),
      (cFull.getD i false || stripEvol K (fun t => cFull.getD t false) e s₀ i 1) = m[i]

/-- Masked eastern observations genuinely realized by some full-line Rule 30 evolution matching
center word `c` on `0 .. c.length - 1`. -/
def GenuineEasternObs (c m : List Bool) : Prop :=
  m.length = c.length ∧
  ∃ x : Int → Bool,
    Rule30SevenCellChannel.segment (fun t => evol x t 0) 0 c.length = c ∧
    Rule30SevenCellChannel.segment (fun t => evol x t 0 || evol x t 1) 0 c.length = m

/-- Full-line genuine eastern observations when a center word `cFull` specifies additional future
lookahead bits beyond `m.length`. -/
def GenuineEasternObsLookahead (cFull m : List Bool) : Prop :=
  m.length ≤ cFull.length ∧
  ∃ x : Int → Bool,
    Rule30SevenCellChannel.segment (fun t => evol x t 0) 0 cFull.length = cFull ∧
    Rule30SevenCellChannel.segment (fun t => evol x t 0 || evol x t 1) 0 m.length = m

private theorem seg7_eq_iff (f : Nat → Bool) :
    ∀ (t : Nat) (l : List Bool),
      Rule30SevenCellChannel.segment f t l.length = l ↔
        ∀ i (hi : i < l.length), f (t + i) = l[i]
  | t, [] => by simp [Rule30SevenCellChannel.segment]
  | t, b :: bs => by
    constructor
    · intro h i hi
      have hinj := List.cons.inj h
      cases i with
      | zero => simpa using hinj.1
      | succ i =>
        have hih := (seg7_eq_iff f (t + 1) bs).mp hinj.2 i (by simpa using hi)
        simpa [show t + (i + 1) = t + 1 + i by omega] using hih
    · intro h
      simp only [List.length_cons, Rule30SevenCellChannel.segment, List.cons.injEq]
      refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), (seg7_eq_iff f (t + 1) bs).mpr ?_⟩
      intro i hi
      have := h (i + 1) (Nat.succ_lt_succ hi)
      simpa [show t + (i + 1) = t + 1 + i by omega] using this

private theorem evol_eq_rh (x : Int → Bool) :
    ∀ (t : Nat) (p : Int), 1 ≤ p → evol x t p = rh x (fun s => evol x s 0) t p
  | 0, _, _ => rfl
  | t + 1, p, hp => by
    show Rule30Jen.rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) =
      Rule30Jen.rule (if p = 1 then evol x t 0 else rh x (fun s => evol x s 0) t (p - 1))
        (rh x (fun s => evol x s 0) t p) (rh x (fun s => evol x s 0) t (p + 1))
    rw [evol_eq_rh x t p hp, evol_eq_rh x t (p + 1) (by omega)]
    by_cases hp1 : p = 1
    · subst hp1; simp
    · rw [ite_eq_right hp1, evol_eq_rh x t (p - 1) (by omega)]

/-- Exact characterization of genuine full-line eastern observations via the driven right half
`Rule30Realization.rh`, using left-permutive realization (`Rule30Realization.realize`). -/
theorem genuineEasternObs_iff_rh (c m : List Bool) :
    GenuineEasternObs c m ↔
      m.length = c.length ∧
      ∃ R : Int → Bool,
        ∀ i (hi : i < m.length),
          (c.getD i false || rh R (fun t => c.getD t false) i 1) = m[i] := by
  constructor
  · rintro ⟨hlen, x, hc, hm⟩
    refine ⟨hlen, x, fun i hi => ?_⟩
    have hc' := (seg7_eq_iff (fun t => evol x t 0) 0 c).mp hc
    have hm' := (seg7_eq_iff (fun t => evol x t 0 || evol x t 1) 0 m).mp (by rwa [← hlen] at hm)
    have hci : evol x i 0 = c.getD i false := by
      have hi' : i < c.length := hlen ▸ hi
      simpa [List.getD_eq_getElem?_getD, hi'] using hc' i hi'
    have hrh : rh x (fun t => c.getD t false) i 1 = evol x i 1 := by
      rw [evol_eq_rh x i 1 (by decide)]
      refine (rh_congr x i (fun s hs => ?_) 1).symm
      have hs' : s < c.length := by omega
      simpa [List.getD_eq_getElem?_getD, hs'] using hc' s hs'
    rw [← hci, hrh]
    simpa using hm' i hi
  · rintro ⟨hlen, R, hR⟩
    let cFun : Nat → Bool := fun t => c.getD t false
    refine ⟨hlen, conf R cFun, ?_, ?_⟩
    · refine (seg7_eq_iff (fun t => evol (conf R cFun) t 0) 0 c).mpr fun i hi => ?_
      rw [Nat.zero_add, (realize R cFun).2 i]
      simp [cFun, List.getD_eq_getElem?_getD, hi]
    · rw [← hlen]
      refine (seg7_eq_iff (fun t => evol (conf R cFun) t 0 || evol (conf R cFun) t 1) 0 m).mpr
        fun i hi => ?_
      rw [Nat.zero_add, (realize R cFun).2 i, evol_conf R cFun i 1, ite_eq_left (by decide)]
      exact hR i hi

private theorem stripEvol_congr (K : Nat) {cExt cExt' : Nat → Bool} (e s₀ : Nat → Bool) :
    ∀ t, (∀ s, s ≤ t → cExt s = cExt' s) →
      ∀ j, stripEvol K cExt e s₀ t j = stripEvol K cExt' e s₀ t j
  | 0, h, j => by
    simp only [stripEvol]
    split
    · exact h 0 (Nat.le_refl 0)
    · rfl
  | t + 1, h, j => by
    simp only [stripEvol]
    split
    · exact h (t + 1) (Nat.le_refl _)
    · split
      · have ih := stripEvol_congr K e s₀ t (fun s hs => h s (by omega))
        rw [ih (j - 1), ih j, ih (j + 1)]
      · rfl

private theorem getD_append_left (c₁ c₂ : List Bool) (i : Nat) (hi : i < c₁.length) :
    (c₁ ++ c₂).getD i false = c₁.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right (c₁ c₂ : List Bool) (i : Nat) :
    (c₁ ++ c₂).getD (c₁.length + i) false = c₂.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right c₁.length i)]

/-- Causal invariance under future center lookahead for every width-`K` eastern strip observer:
appending arbitrary future center bits beyond `|m|` never restricts the admitted masked words. -/
theorem easternStripObs_lookahead_invariant (K : Nat) (c lookahead m : List Bool)
    (hm : m.length = c.length) :
    EasternStripObsLookahead K (c ++ lookahead) m ↔ EasternStripObs K c m := by
  constructor
  · rintro ⟨_, e, s₀, h⟩
    refine ⟨hm, e, s₀, fun i hi => ?_⟩
    have hci : (c ++ lookahead).getD i false = c.getD i false :=
      getD_append_left c lookahead i (by omega)
    have hst : stripEvol K (fun t => (c ++ lookahead).getD t false) e s₀ i 1 =
        stripEvol K (fun t => c.getD t false) e s₀ i 1 :=
      stripEvol_congr K e s₀ i (fun s hs => getD_append_left c lookahead s (by omega)) 1
    simpa only [hci, hst] using h i hi
  · rintro ⟨_, e, s₀, h⟩
    refine ⟨by simp [hm], e, s₀, fun i hi => ?_⟩
    have hci : (c ++ lookahead).getD i false = c.getD i false :=
      getD_append_left c lookahead i (by omega)
    have hst : stripEvol K (fun t => (c ++ lookahead).getD t false) e s₀ i 1 =
        stripEvol K (fun t => c.getD t false) e s₀ i 1 :=
      stripEvol_congr K e s₀ i (fun s hs => getD_append_left c lookahead s (by omega)) 1
    simpa only [hci, hst] using h i hi

/-- Causal invariance under future center lookahead for genuine full-line Rule 30 evolutions:
every genuine eastern observation on `c` extends to any future center continuation `c ++ lookahead`. -/
theorem genuineEasternObs_lookahead_invariant (c lookahead m : List Bool)
    (hm : m.length = c.length) :
    GenuineEasternObsLookahead (c ++ lookahead) m ↔ GenuineEasternObs c m := by
  constructor
  · rintro ⟨_, x, hc, hobs⟩
    refine ⟨hm, x, ?_, by rwa [← hm]⟩
    have htake := congrArg (List.take c.length) hc
    rw [List.length_append, seg7_take_le _ _ _ _ (Nat.le_add_right c.length lookahead.length)] at htake
    simpa [List.take_left] using htake
  · intro hgen
    obtain ⟨_, R, hR⟩ := (genuineEasternObs_iff_rh c m).mp hgen
    let cFull := c ++ lookahead
    let cFun : Nat → Bool := fun t => cFull.getD t false
    refine ⟨by simp [hm], conf R cFun, ?_, ?_⟩
    · refine (seg7_eq_iff (fun t => evol (conf R cFun) t 0) 0 cFull).mpr fun i hi => ?_
      rw [Nat.zero_add, (realize R cFun).2 i]
      simp [cFun, List.getD_eq_getElem?_getD, hi]
    · refine (seg7_eq_iff (fun t => evol (conf R cFun) t 0 || evol (conf R cFun) t 1) 0 m).mpr
        fun i hi => ?_
      rw [Nat.zero_add, (realize R cFun).2 i, evol_conf R cFun i 1, ite_eq_left (by decide)]
      have hci : cFun i = c.getD i false := getD_append_left c lookahead i (by omega)
      have hrh : rh R cFun i 1 = rh R (fun t => c.getD t false) i 1 :=
        rh_congr R i (fun s hs => getD_append_left c lookahead s (by omega)) 1
      rw [hci, hrh]
      exact hR i hi

private theorem stripEvol_eq_evol (K : Nat) (x : Int → Bool) (c : List Bool)
    (hc : ∀ t, t < c.length → c.getD t false = evol x t 0) :
    ∀ t, t < c.length → ∀ j, j ≤ K + 1 →
      stripEvol K (fun s => c.getD s false)
        (fun s => evol x s ((K + 1 : Nat) : Int))
        (fun j => evol x 0 (j : Int)) t j = evol x t (j : Int)
  | 0, ht, j, hj => by
    simp only [stripEvol]
    by_cases hj0 : j = 0
    · subst hj0; simpa using hc 0 ht
    · rw [ite_eq_right hj0]
      by_cases hjK : j ≤ K
      · rw [ite_eq_left hjK]
      · rw [ite_eq_right hjK, show j = K + 1 by omega]
  | t + 1, ht, j, hj => by
    simp only [stripEvol]
    by_cases hj0 : j = 0
    · subst hj0; simpa using hc (t + 1) ht
    · rw [ite_eq_right hj0]
      by_cases hjK : j ≤ K
      · rw [ite_eq_left hjK]
        have ih := stripEvol_eq_evol K x c hc t (by omega)
        rw [ih (j - 1) (by omega), ih j (by omega), ih (j + 1) (by omega)]
        show Rule30Jen.rule (evol x t ((j - 1 : Nat) : Int)) (evol x t (j : Int))
            (evol x t ((j + 1 : Nat) : Int)) =
          Rule30Jen.rule (evol x t ((j : Int) - 1)) (evol x t (j : Int))
            (evol x t ((j : Int) + 1))
        rw [show ((j - 1 : Nat) : Int) = (j : Int) - 1 by omega,
          show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega]
      · rw [ite_eq_right hjK, show j = K + 1 by omega]

/-- Soundness of the width-`K` eastern strip observer for every width `K : Nat`: every genuine
full-line Rule 30 eastern observation is admitted by `EasternStripObs K`. -/
theorem easternStripObs_of_genuine (K : Nat) (c m : List Bool) :
    GenuineEasternObs c m → EasternStripObs K c m := by
  rintro ⟨hlen, x, hc, hm⟩
  have hc' := (seg7_eq_iff (fun t => evol x t 0) 0 c).mp hc
  have hm' := (seg7_eq_iff (fun t => evol x t 0 || evol x t 1) 0 m).mp (by rwa [← hlen] at hm)
  have hagree : ∀ t, t < c.length → c.getD t false = evol x t 0 := fun t ht => by
    simpa [List.getD_eq_getElem?_getD, ht] using (hc' t ht).symm
  refine ⟨hlen, fun s => evol x s ((K + 1 : Nat) : Int), fun j => evol x 0 (j : Int),
    fun i hi => ?_⟩
  have hi' : i < c.length := hlen ▸ hi
  rw [stripEvol_eq_evol K x c hagree i hi' 1 (by omega), hagree i hi']
  simpa using hm' i hi

private theorem stripEvol_restrict {K K' : Nat} (hKK' : K ≤ K') (cExt e' s₀' : Nat → Bool) :
    ∀ t j, j ≤ K + 1 →
      stripEvol K cExt (fun s => stripEvol K' cExt e' s₀' s (K + 1)) s₀' t j =
        stripEvol K' cExt e' s₀' t j
  | 0, j, hj => by
    simp only [stripEvol]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · rw [ite_eq_right hj0, ite_eq_right hj0]
      by_cases hjK : j ≤ K
      · rw [ite_eq_left hjK, ite_eq_left (by omega : j ≤ K')]
      · have hjeq : j = K + 1 := by omega
        subst hjeq
        simp only [show ¬ (K + 1 ≤ K) by omega, ↓reduceIte,
          show K + 1 ≠ 0 by omega]
  | t + 1, j, hj => by
    simp only [stripEvol]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · rw [ite_eq_right hj0, ite_eq_right hj0]
      by_cases hjK : j ≤ K
      · rw [ite_eq_left hjK, ite_eq_left (by omega : j ≤ K')]
        have ih := stripEvol_restrict hKK' cExt e' s₀' t
        rw [ih (j - 1) (by omega), ih j (by omega), ih (j + 1) (by omega)]
      · have hjeq : j = K + 1 := by omega
        subst hjeq
        simp only [show ¬ (K + 1 ≤ K) by omega, ↓reduceIte,
          show K + 1 ≠ 0 by omega]

/-- Width antitonicity across all observer widths `0 ≤ K ≤ K'`: wider eastern strip observers
impose at least as many constraints as narrower ones. -/
theorem easternStripObs_anti {K K' : Nat} (hKK' : K ≤ K') (c m : List Bool) :
    EasternStripObs K' c m → EasternStripObs K c m := by
  rintro ⟨hlen, e', s₀', h⟩
  refine ⟨hlen, fun s => stripEvol K' (fun t => c.getD t false) e' s₀' s (K + 1), s₀',
    fun i hi => ?_⟩
  rw [stripEvol_restrict hKK' (fun t => c.getD t false) e' s₀' i 1 (by omega)]
  exact h i hi

theorem stripEvol_zero_col (K : Nat) (cExt e s₀ : Nat → Bool) (t : Nat) :
    stripEvol K cExt e s₀ t 0 = cExt t := by
  cases t <;> simp [stripEvol]

theorem stripEvol_east_col (K : Nat) (cExt e s₀ : Nat → Bool) (t : Nat) :
    stripEvol K cExt e s₀ t (K + 1) = e t := by
  cases t <;> simp [stripEvol, show ¬ (K + 1 ≤ K) by omega]

private theorem stripEvol_shift (K : Nat) (c₁ c₂ : List Bool) (e s₀ : Nat → Bool) :
    ∀ t j, j ≤ K + 1 →
      stripEvol K (fun s => c₂.getD s false)
        (fun s => e (c₁.length + s))
        (fun j => stripEvol K (fun s => (c₁ ++ c₂).getD s false) e s₀ c₁.length j) t j =
      stripEvol K (fun s => (c₁ ++ c₂).getD s false) e s₀ (c₁.length + t) j
  | 0, j, hj => by
    simp only [stripEvol, Nat.add_zero]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl, stripEvol_zero_col]
      simpa using (getD_append_right c₁ c₂ 0).symm
    · rw [ite_eq_right hj0]
      by_cases hjK : j ≤ K
      · rw [ite_eq_left hjK]
      · rw [ite_eq_right hjK, show j = K + 1 by omega, stripEvol_east_col]
  | t + 1, j, hj => by
    simp only [stripEvol]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact (getD_append_right c₁ c₂ (t + 1)).symm
    · rw [ite_eq_right hj0, ite_eq_right hj0]
      by_cases hjK : j ≤ K
      · rw [ite_eq_left hjK, ite_eq_left hjK]
        have ih := stripEvol_shift K c₁ c₂ e s₀ t
        rw [ih (j - 1) (by omega), ih j (by omega), ih (j + 1) (by omega)]
        rfl
      · have hjeq : j = K + 1 := by omega
        subst hjeq
        simp [show ¬ (K + 1 ≤ K) by omega]
        rfl

/-- Submultiplicative block splitting for every width-`K` eastern strip observer. -/
theorem easternStripObs_append_split (K : Nat) {c₁ c₂ m₁ m₂ : List Bool}
    (h₁ : c₁.length = m₁.length) :
    EasternStripObs K (c₁ ++ c₂) (m₁ ++ m₂) →
      EasternStripObs K c₁ m₁ ∧ EasternStripObs K c₂ m₂ := by
  rintro ⟨hlen, e, s₀, h⟩
  simp only [List.length_append] at hlen
  have h₂ : m₂.length = c₂.length := by omega
  constructor
  · refine ⟨h₁.symm, e, s₀, fun i hi => ?_⟩
    have hci : (c₁ ++ c₂).getD i false = c₁.getD i false := getD_append_left c₁ c₂ i (by omega)
    have hst : stripEvol K (fun t => (c₁ ++ c₂).getD t false) e s₀ i 1 =
        stripEvol K (fun t => c₁.getD t false) e s₀ i 1 :=
      stripEvol_congr K e s₀ i (fun s hs => getD_append_left c₁ c₂ s (by omega)) 1
    have hi' : i < (m₁ ++ m₂).length := by simp; omega
    have hspec := h i hi'
    rw [hci, hst, List.getElem_append_left hi] at hspec
    exact hspec
  · refine ⟨h₂, fun s => e (c₁.length + s),
      fun j => stripEvol K (fun s => (c₁ ++ c₂).getD s false) e s₀ c₁.length j,
      fun i hi => ?_⟩
    rw [stripEvol_shift K c₁ c₂ e s₀ i 1 (by omega), ← getD_append_right c₁ c₂ i]
    have hi' : c₁.length + i < (m₁ ++ m₂).length := by simp; omega
    have hspec := h (c₁.length + i) hi'
    have hidx : (m₁ ++ m₂)[c₁.length + i]'hi' = m₂[i]'hi := by
      rw [List.getElem_append_right (by omega : m₁.length ≤ c₁.length + i)]
      congr 1; omega
    rwa [hidx] at hspec

private theorem evol_time_shift (x : Int → Bool) (t₁ : Nat) :
    ∀ (t₂ : Nat) (p : Int), evol (evol x t₁) t₂ p = evol x (t₁ + t₂) p
  | 0, _ => rfl
  | t₂ + 1, p => by
    show Rule30Jen.rule (evol (evol x t₁) t₂ (p - 1)) (evol (evol x t₁) t₂ p)
        (evol (evol x t₁) t₂ (p + 1)) =
      Rule30Jen.rule (evol x (t₁ + t₂) (p - 1)) (evol x (t₁ + t₂) p) (evol x (t₁ + t₂) (p + 1))
    rw [evol_time_shift x t₁ t₂ (p - 1), evol_time_shift x t₁ t₂ p, evol_time_shift x t₁ t₂ (p + 1)]

/-- Submultiplicative block splitting for genuine full-line eastern observations. -/
theorem genuineEasternObs_append_split {c₁ c₂ m₁ m₂ : List Bool}
    (h₁ : c₁.length = m₁.length) :
    GenuineEasternObs (c₁ ++ c₂) (m₁ ++ m₂) →
      GenuineEasternObs c₁ m₁ ∧ GenuineEasternObs c₂ m₂ := by
  rintro ⟨hlen, x, hc, hm⟩
  simp only [List.length_append] at hlen
  have h₂ : m₂.length = c₂.length := by omega
  rw [List.length_append, seg7_add, Nat.zero_add] at hc hm
  have hc_parts := List.append_inj hc (by simp [seg7_length])
  have hm_parts := List.append_inj hm (by simp [seg7_length, h₁])
  constructor
  · exact ⟨h₁.symm, x, hc_parts.1, hm_parts.1⟩
  · refine ⟨h₂, evol x c₁.length, ?_, ?_⟩
    · have hfun0 : (fun t => evol (evol x c₁.length) t 0) = (fun t => evol x (c₁.length + t) 0) := by
        funext t; exact evol_time_shift x c₁.length t 0
      rw [hfun0]
      have hshift : ∀ n s,
          Rule30SevenCellChannel.segment (fun t => evol x (c₁.length + t) 0) s n =
            Rule30SevenCellChannel.segment (fun t => evol x t 0) (c₁.length + s) n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro s
          simp only [Rule30SevenCellChannel.segment, List.cons.injEq, true_and]
          simpa only [show c₁.length + (s + 1) = c₁.length + s + 1 by omega] using ih (s + 1)
      simpa only [Nat.add_zero] using (hshift c₂.length 0).trans hc_parts.2
    · have hfun1 : (fun t => evol (evol x c₁.length) t 0 || evol (evol x c₁.length) t 1) =
          (fun t => evol x (c₁.length + t) 0 || evol x (c₁.length + t) 1) := by
        funext t; rw [evol_time_shift, evol_time_shift]
      rw [hfun1]
      have hshift : ∀ n s,
          Rule30SevenCellChannel.segment (fun t => evol x (c₁.length + t) 0 || evol x (c₁.length + t) 1) s n =
            Rule30SevenCellChannel.segment (fun t => evol x t 0 || evol x t 1) (c₁.length + s) n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro s
          simp only [Rule30SevenCellChannel.segment, List.cons.injEq, true_and]
          simpa only [show c₁.length + (s + 1) = c₁.length + s + 1 by omega] using ih (s + 1)
      simpa only [Nat.add_zero] using (hshift c₂.length 0).trans hm_parts.2

/-- Exact characterization at observer width `K = 0`: the strip imposes no constraint beyond the
OR-mask (`c[i] = true → m[i] = true`), so `0^n` admits all `2 ^ n` binary words. -/
theorem easternStripObs_zero_width (c m : List Bool) :
    EasternStripObs 0 c m ↔
      m.length = c.length ∧
      ∀ i (hc : i < c.length) (hm : i < m.length), c[i] = true → m[i] = true := by
  have hcol1 (cExt e s₀ : Nat → Bool) (t : Nat) : stripEvol 0 cExt e s₀ t 1 = e t :=
    stripEvol_east_col 0 cExt e s₀ t
  constructor
  · rintro ⟨hlen, e, s₀, h⟩
    refine ⟨hlen, fun i hc hm hci => ?_⟩
    have hi := h i hm
    rw [hcol1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some, hci,
      Bool.true_or] at hi
    exact hi.symm
  · rintro ⟨hlen, h⟩
    refine ⟨hlen, fun t => m.getD t false, fun _ => false, fun i hi => ?_⟩
    have hc : i < c.length := hlen ▸ hi
    rw [hcol1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hi,
      Option.getD_some, Option.getD_some]
    cases hci : c[i]
    · rfl
    · rw [Bool.true_or]; exact (h i hc hi hci).symm

/-- The `n + 1` monotone binary words `0^r 1^(n - r)` (`0 ≤ r ≤ n`). -/
def zeroRunWords (n : Nat) : List (List Bool) :=
  (List.range (n + 1)).map (fun r => List.replicate r false ++ List.replicate (n - r) true)

/-- Exact cardinality of `zeroRunWords n`: `n + 1`. -/
theorem zeroRunWords_length (n : Nat) : (zeroRunWords n).length = n + 1 := by
  simp [zeroRunWords]

private theorem count_false_zeroRunWord (n r : Nat) :
    (List.replicate r false ++ List.replicate (n - r) true).count false = r := by
  simp [List.count_append, List.count_replicate]

/-- All `n + 1` words in `zeroRunWords n` are pairwise distinct. -/
theorem zeroRunWords_nodup (n : Nat) : (zeroRunWords n).Nodup := by
  apply Rule30Jen.nodup_map_of_inj _ List.nodup_range
  intro r₁ _ r₂ _ heq
  have hcnt := congrArg (fun l => l.count false) heq
  simpa only [count_false_zeroRunWord] using hcnt

private theorem mem_zeroRunWords_iff (n : Nat) (m : List Bool) :
    m ∈ zeroRunWords n ↔
      m.length = n ∧
      ∀ i j (hi : i < m.length) (hj : j < m.length), i ≤ j → m[i] = true → m[j] = true := by
  constructor
  · intro hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    have hrn : r ≤ n := by have := List.mem_range.mp hr; omega
    refine ⟨by simp; omega, fun i j hi hj hij hmi => ?_⟩
    have hri : r ≤ i := by
      by_cases hlt : i < r
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hmi
        cases hmi
      · omega
    rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  · rintro ⟨hlen, hmono⟩
    suffices haux : ∀ l : List Bool,
        (∀ i j (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i] = true → l[j] = true) →
        ∃ r ≤ l.length, l = List.replicate r false ++ List.replicate (l.length - r) true by
      obtain ⟨r, hr, heq⟩ := haux m hmono
      refine List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), ?_⟩
      simpa only [hlen] using heq.symm
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, Nat.le_refl 0, rfl⟩
    | cons b bs ih =>
      intro hmb
      cases b
      · have hbs : ∀ i j (hi : i < bs.length) (hj : j < bs.length),
            i ≤ j → bs[i] = true → bs[j] = true := fun i j hi hj hij hbi => by
          simpa using hmb (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (Nat.succ_le_succ hij) (by simpa using hbi)
        obtain ⟨r, hr, heq⟩ := ih hbs
        refine ⟨r + 1, Nat.succ_le_succ hr, ?_⟩
        simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, List.replicate_succ,
          List.cons_append, List.cons.injEq, true_and]
        exact heq
      · refine ⟨0, Nat.zero_le _, ?_⟩
        simp only [List.replicate_zero, List.nil_append, Nat.sub_zero]
        apply List.ext_getElem (by simp)
        intro i hi _
        rw [List.getElem_replicate]
        exact hmb 0 i (Nat.zero_lt_succ _) hi (Nat.zero_le i) rfl

/-- Strictly ahead of the light cone of a single right-half seed at `r + 1` beside an all-white
center column, `Rule30Realization.rh` vanishes. -/
theorem rh_single_lt (r : Nat) :
    ∀ (t : Nat) (p : Int), 1 ≤ p → p + (t : Int) < (r + 1 : Int) →
      rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t p = false
  | 0, p, _, hlt => by
    simp only [rh, decide_eq_false_iff_not]; omega
  | t + 1, p, hp, hlt => by
    show Rule30Jen.rule
      (if p = 1 then false else rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t (p - 1))
      (rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t p)
      (rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t (p + 1)) = false
    rw [rh_single_lt r t p hp (by omega), rh_single_lt r t (p + 1) (by omega) (by omega)]
    by_cases hp1 : p = 1
    · rw [ite_eq_left hp1]; rfl
    · rw [ite_eq_right hp1, rh_single_lt r t (p - 1) (by omega) (by omega)]; rfl

private theorem rh_single_edge (r : Nat) :
    ∀ (t : Nat) (p : Int), 1 ≤ p → p + (t : Int) = (r + 1 : Int) →
      rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t p = true
  | 0, p, _, heq => by
    simp only [rh, decide_eq_true_eq]; omega
  | t + 1, p, hp, heq => by
    show Rule30Jen.rule
      (if p = 1 then false else rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t (p - 1))
      (rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t p)
      (rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t (p + 1)) = true
    rw [rh_single_lt r t p hp (by omega), rh_single_edge r t (p + 1) (by omega) (by omega)]
    by_cases hp1 : p = 1
    · rw [ite_eq_left hp1]; rfl
    · rw [ite_eq_right hp1, rh_single_lt r t (p - 1) (by omega) (by omega)]; rfl

/-- From time `r` onward, column `1` of `Rule30Realization.rh` driven by an all-white center
column with a single right-half seed at `r + 1` stays black. -/
theorem rh_single_col1_ge (r : Nat) :
    ∀ t, r ≤ t → rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t 1 = true
  | 0, h => by
    have hr : r = 0 := by omega
    subst hr
    exact rh_single_edge 0 0 1 (by decide) (by omega)
  | t + 1, h => by
    by_cases hrt : r ≤ t
    · show Rule30Jen.rule false
        (rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t 1)
        (rh (fun q => decide (q = (r + 1 : Int))) (fun _ => false) t 2) = true
      rw [rh_single_col1_ge r t hrt]
      rfl
    · exact rh_single_edge r (t + 1) 1 (by decide) (by omega)

private theorem getD_replicate_false (n t : Nat) :
    (List.replicate n false).getD t false = false := by
  by_cases ht : t < n
  · simp [List.getD_eq_getElem?_getD, ht]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

private theorem stripEvol_one_white_mono (e s₀ : Nat → Bool) (n : Nat) :
    ∀ i d,
      stripEvol 1 (fun t => (List.replicate n false).getD t false) e s₀ i 1 = true →
      stripEvol 1 (fun t => (List.replicate n false).getD t false) e s₀ (i + d) 1 = true
  | i, 0, hi => hi
  | i, d + 1, hi => by
    have ih := stripEvol_one_white_mono e s₀ n i d hi
    show Rule30Jen.rule
      (stripEvol 1 (fun t => (List.replicate n false).getD t false) e s₀ (i + d) 0)
      (stripEvol 1 (fun t => (List.replicate n false).getD t false) e s₀ (i + d) 1)
      (stripEvol 1 (fun t => (List.replicate n false).getD t false) e s₀ (i + d) 2) = true
    rw [stripEvol_zero_col, getD_replicate_false, ih]
    rfl

/-- Exact full-line zero-run classification: on the all-white center word `0^n`, the genuine
masked eastern observations are exactly the `n + 1` monotone words `zeroRunWords n`. -/
theorem genuineEasternObs_replicate_false (n : Nat) (m : List Bool) :
    GenuineEasternObs (List.replicate n false) m ↔ m ∈ zeroRunWords n := by
  constructor
  · intro hgen
    have h1 := easternStripObs_of_genuine 1 (List.replicate n false) m hgen
    obtain ⟨hlen, e, s₀, h⟩ := h1
    refine (mem_zeroRunWords_iff n m).mpr ⟨by simpa using hlen, fun i j hi hj hij hmi => ?_⟩
    have hi' := h i hi
    have hj' := h j hj
    rw [getD_replicate_false, Bool.false_or] at hi' hj'
    rw [← hj', ← show i + (j - i) = j by omega]
    exact stripEvol_one_white_mono e s₀ n i (j - i) (hi'.trans hmi)
  · intro hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
    have hrn : r ≤ n := by have := List.mem_range.mp hr; omega
    refine (genuineEasternObs_iff_rh (List.replicate n false) _).mpr
      ⟨by simp; omega, fun q => decide (q = (r + 1 : Int)), fun i hi => ?_⟩
    have hcfun : (fun t => (List.replicate n false).getD t false) = (fun _ => false) := by
      funext t; exact getD_replicate_false n t
    rw [getD_replicate_false, Bool.false_or, hcfun]
    by_cases hir : i < r
    · rw [rh_single_lt r i 1 (by decide) (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · rw [rh_single_col1_ge r i (by omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]

/-- Exact all-`K ≥ 1` zero-run classification: for every observer width `K ≥ 1`, the width-`K`
eastern strip observer on `0^n` admits exactly `zeroRunWords n` (`n + 1` words). -/
theorem easternStripObs_replicate_false {K : Nat} (hK : 1 ≤ K) (n : Nat) (m : List Bool) :
    EasternStripObs K (List.replicate n false) m ↔ m ∈ zeroRunWords n := by
  constructor
  · intro hKobs
    have h1 := easternStripObs_anti hK (List.replicate n false) m hKobs
    obtain ⟨hlen, e, s₀, h⟩ := h1
    refine (mem_zeroRunWords_iff n m).mpr ⟨by simpa using hlen, fun i j hi hj hij hmi => ?_⟩
    have hi' := h i hi
    have hj' := h j hj
    rw [getD_replicate_false, Bool.false_or] at hi' hj'
    rw [← hj', ← show i + (j - i) = j by omega]
    exact stripEvol_one_white_mono e s₀ n i (j - i) (hi'.trans hmi)
  · intro hmem
    exact easternStripObs_of_genuine K (List.replicate n false) m
      ((genuineEasternObs_replicate_false n m).mpr hmem)

/-- Complete hierarchy collapse on white center runs: for every `K ≥ 1`, `n : Nat`, and `m`, the
width-`K` eastern strip observer coincides identically with the exact full-line eastern channel. -/
theorem easternStripObs_hierarchy_collapse_replicate_false {K : Nat} (hK : 1 ≤ K)
    (n : Nat) (m : List Bool) :
    EasternStripObs K (List.replicate n false) m ↔
      GenuineEasternObs (List.replicate n false) m :=
  (easternStripObs_replicate_false hK n m).trans (genuineEasternObs_replicate_false n m).symm

end Ruliology.CellularAutomata.Rule30EasternChannelAndEntropy
