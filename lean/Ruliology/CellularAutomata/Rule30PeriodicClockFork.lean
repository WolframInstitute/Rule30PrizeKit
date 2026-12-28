module

public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30MaskedForkRate
public import Ruliology.CellularAutomata.Rule30PastSwap
public import Ruliology.CellularAutomata.Rule30DelayedPastFork
public import Ruliology.CellularAutomata.Rule30SevenCellChannel
public import Ruliology.CellularAutomata.Rule30OddBlackMetallicCapacity

/-!
# Periodic-clock fork horizons, renewal collapse, and reader criteria

Universal horizon bounds for same-phase past forks beside periodic columns in locally Rule 30
evolutions with a leftmost black cell, together with exact word-count laws for the three-state
masked-observation automaton `Rule30MaskedForkRate.words` and sharpened single-seed reader
criteria.

- Renewal and exact counts (`words_nodup_and_double_black_renewal`,
  `words_multiPulse_exact_and_metallic`): `Rule30MaskedForkRate.words c s` is duplicate-free, any
  double-black pair `true :: true` resets the automaton to state `free` independently of its
  entering state, every repeated multi-pulse clock `(0^a_i 1^(b_i + 2))^k` achieves the exact
  count `(∏_i (a_i + 1))^k`, and every repeated odd-black clock `(0^a 1)^k` matches
  `Rule30OddBlackMetallicCapacity.metallicCount a k`.
- General finite-configuration forks (`finite_channel_fork`, `finite_channel_phase_fork`,
  `double_black_multiPulse_fork`, `odd_black_metallic_fork`): any `Rule30HorizontalDiversity.Covers`
  channel produces a `ConfigPastFork` at column `p` of any configuration with leftmost black cell
  `lo ≤ p`, with explicit phase-aligned age bounds. Specializations cover multi-pulse double-black
  clocks and odd-black metallic-ratio clocks.
- Single-seed seven-cell horizon and reader criteria (`configPastFork_seed_iff_pastFork`,
  `sevenCell_periodic_fork`, `sevenCell_same_edges_fork`, `problem1_of_sevenCell_read_scales`,
  `problem1_of_quad_read_scales`): connects `ConfigPastFork` on `seed` to `Rule30PastSwap.PastFork`,
  lowers the exponential horizon base in `Rule30MaskedForkRate.fast_fork` from `2^(K/2)` to
  `24 * 63^K / 53^K`, preserves diagonal phases through depth `W`, and reduces `Problem1` to a
  window reader growing like `(63 / 53)^K` (or `2^m` at width `4 * m`).
- Converse origin and linear-age barriers (`finite_left_fork_age_lower_bound_and_origin_barrier`):
  every fork of agreement width `K` beside a leftmost black cell satisfies `K ≤ j + (p - lo).toNat`,
  and truncating `Rule30DelayedPastFork` yields finite-seed witnesses for every `(M, Q, K)` with
  `ConfigPastFork y 0 K M (M + Q * (M + 11))`.

Problem 1 and the reader hypotheses remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodicClockFork

open Rule30Jen Rule30Realization

/-- Concatenate `k` copies of the Boolean word `w`. -/
def repWord : Nat → List Bool → List Bool
  | 0, _ => []
  | k + 1, w => w ++ repWord k w

/-- Concatenate pulses of `a` white ticks followed by `b + 2` black ticks. -/
def multiPulseWord : List (Nat × Nat) → List Bool
  | [] => []
  | (a, b) :: rest => List.replicate a false ++ List.replicate (b + 2) true ++ multiPulseWord rest

/-- Opposite readings beside a white column `p` at times `i` and `j`, propagating across `p - 1`
(and `p - 2` once `1 ≤ K`) while the next `K` masked observations and left-hand row entries agree. -/
def ConfigPastFork (x : Int → Bool) (p : Int) (K i j : Nat) : Prop :=
  evol x i p = false ∧ evol x j p = false ∧
  evol x i (p + 1) ≠ evol x j (p + 1) ∧
  evol x i (p - 1) ≠ evol x j (p - 1) ∧
  (1 ≤ K → evol x i (p - 2) ≠ evol x j (p - 2)) ∧
  (∀ a < K, Rule30FiniteMaskedJen.orCol x p (i + 1 + a) =
    Rule30FiniteMaskedJen.orCol x p (j + 1 + a)) ∧
  Rule30LateObservation.Agree (evol x (i + 1)) (evol x (j + 1)) (p - (K : Int)) p

/-- Window reader predicate on the single-seed orbit generalizing
`Rule30MaskedForkRate.ReadsAt` to an arbitrary upper age bound `B` and agreement width `K`. -/
def ReadsWindowAt (M Q B K : Nat) : Prop :=
  ∀ i j, M ≤ i → i < j → Q ∣ j - i → j ≤ B →
    cell i 0 = false → cell j 0 = false →
    (∀ t, i / 2 ≤ t → t ≤ i + K + 1 → cell t 0 = cell (t + (j - i)) 0) →
    Rule30LateObservation.Agree (cell (i + 1)) (cell (j + 1)) (-((K : Nat) : Int)) 0 →
    cell i 1 = cell j 1

/-! ### Private list, periodicity, and spatial-shift helpers -/

private theorem nodup_map_cons (b : Bool) {ws : List (List Bool)} (h : ws.Nodup) :
    (Rule30MaskedForkRate.addBit b ws).Nodup := by
  unfold Rule30MaskedForkRate.addBit
  induction ws with
  | nil => simp
  | cons w rest ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at h ⊢
    refine ⟨?_, ih h.2⟩
    rintro ⟨u, hu, heq⟩
    have := (List.cons.inj heq).2
    exact h.1 (this ▸ hu)

private theorem nodup_append_of_disjoint {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons a rest ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append] at hx ⊢
    refine ⟨?_, ih hx.2 (fun b hb => hdisj b (List.mem_cons_of_mem a hb))⟩
    rintro (hmem | hmem)
    · exact hx.1 hmem
    · exact hdisj a (List.mem_cons_self ..) hmem

private theorem addBit_disjoint (xs ys : List (List Bool)) :
    ∀ w ∈ Rule30MaskedForkRate.addBit false xs, w ∉ Rule30MaskedForkRate.addBit true ys := by
  intro w hw hy
  unfold Rule30MaskedForkRate.addBit at hw hy
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
  obtain ⟨v, _, heq⟩ := List.mem_map.mp hy
  exact Bool.noConfusion (List.cons.inj heq).1

private theorem words_nodup (c : List Bool) :
    ∀ s : Rule30MaskedForkRate.State, (Rule30MaskedForkRate.words c s).Nodup := by
  induction c with
  | nil => intro s; cases s <;> simp [Rule30MaskedForkRate.words]
  | cons b rest ih =>
    intro s
    cases s <;> cases b <;> simp only [Rule30MaskedForkRate.words]
    · exact nodup_append_of_disjoint
        (nodup_map_cons false (ih .free))
        (nodup_map_cons true (ih .black))
        (addBit_disjoint _ _)
    · exact nodup_map_cons true (ih .free)
    · exact nodup_map_cons false (ih .free)
    · exact nodup_map_cons true (ih .free)
    · exact nodup_map_cons true (ih .black)
    · exact nodup_map_cons true (ih .white)

private theorem words_double_true (v : List Bool) (s : Rule30MaskedForkRate.State) :
    Rule30MaskedForkRate.words (true :: true :: v) s =
      (Rule30MaskedForkRate.words v .free).map (fun w => true :: true :: w) := by
  cases s <;> simp [Rule30MaskedForkRate.words, Rule30MaskedForkRate.addBit, List.map_map,
    Function.comp_def]

private theorem words_append_const {v : List Bool} {C : Nat}
    (hv : ∀ s : Rule30MaskedForkRate.State, (Rule30MaskedForkRate.words v s).length = C) :
    ∀ (u : List Bool) (s : Rule30MaskedForkRate.State),
      (Rule30MaskedForkRate.words (u ++ v) s).length =
        (Rule30MaskedForkRate.words u s).length * C := by
  intro u
  induction u with
  | nil =>
    intro s
    simp [Rule30MaskedForkRate.words, hv s]
  | cons b rest ih =>
    intro s
    cases s <;> cases b <;>
      simp [Rule30MaskedForkRate.words, Rule30MaskedForkRate.addBit, ih, Nat.add_mul]

private theorem words_rep_double_true_len (u : List Bool) (k : Nat) :
    (Rule30MaskedForkRate.words (repWord k (u ++ [true, true])) .free).length =
      (Rule30MaskedForkRate.words (u ++ [true, true]) .free).length ^ k := by
  induction k with
  | zero => simp [repWord, Rule30MaskedForkRate.words]
  | succ k ih =>
    have htail : ∀ s : Rule30MaskedForkRate.State,
        (Rule30MaskedForkRate.words (true :: true :: repWord k (u ++ [true, true])) s).length =
          (Rule30MaskedForkRate.words (repWord k (u ++ [true, true])) .free).length := by
      intro s
      rw [words_double_true, List.length_map]
    have hconst : ∀ s : Rule30MaskedForkRate.State,
        (Rule30MaskedForkRate.words (u ++ (true :: true :: repWord k (u ++ [true, true]))) s).length =
          (Rule30MaskedForkRate.words u s).length *
            (Rule30MaskedForkRate.words (repWord k (u ++ [true, true])) .free).length :=
      words_append_const htail u
    have hsingle : (Rule30MaskedForkRate.words (u ++ [true, true]) .free).length =
        (Rule30MaskedForkRate.words u .free).length := by
      have h1 : ∀ s : Rule30MaskedForkRate.State,
          (Rule30MaskedForkRate.words [true, true] s).length = 1 := by
        intro s
        rw [words_double_true, List.length_map]
        rfl
      simpa using words_append_const h1 u .free
    rw [repWord, List.append_assoc]
    change (Rule30MaskedForkRate.words
      (u ++ (true :: true :: repWord k (u ++ [true, true]))) .free).length = _
    rw [hconst .free, ih, hsingle, Nat.pow_succ, Nat.mul_comm]

/-- Public renewal law: `Rule30MaskedForkRate.words` is duplicate-free, any double-black pair
resets the automaton to state `free`, and repeating any block ending in `true, true` multiplies
word counts geometrically. -/
theorem words_nodup_and_double_black_renewal :
    (∀ (c : List Bool) (s : Rule30MaskedForkRate.State),
      (Rule30MaskedForkRate.words c s).Nodup) ∧
    (∀ (v : List Bool) (s : Rule30MaskedForkRate.State),
      Rule30MaskedForkRate.words (true :: true :: v) s =
        (Rule30MaskedForkRate.words v .free).map (fun w => true :: true :: w)) ∧
    (∀ (u : List Bool) (k : Nat),
      (Rule30MaskedForkRate.words (repWord k (u ++ [true, true])) .free).length =
        (Rule30MaskedForkRate.words (u ++ [true, true]) .free).length ^ k) :=
  ⟨words_nodup, words_double_true, words_rep_double_true_len⟩

private theorem words_rep_true_ge2_len (b : Nat) (rest : List Bool) :
    ∀ s : Rule30MaskedForkRate.State,
      (Rule30MaskedForkRate.words (List.replicate (b + 2) true ++ rest) s).length =
        (Rule30MaskedForkRate.words rest .free).length := by
  induction b with
  | zero =>
    intro s
    change (Rule30MaskedForkRate.words (true :: true :: rest) s).length = _
    rw [words_double_true, List.length_map]
  | succ b ih =>
    intro s
    rw [show b + 1 + 2 = (b + 2) + 1 by omega, List.replicate_succ, List.cons_append]
    cases s <;> simp [Rule30MaskedForkRate.words, Rule30MaskedForkRate.addBit, ih]

private theorem words_rep_false_len_const (a : Nat) (tail : List Bool) (C : Nat)
    (hfree : (Rule30MaskedForkRate.words tail .free).length = C)
    (hblack : (Rule30MaskedForkRate.words tail .black).length = C) :
    (Rule30MaskedForkRate.words (List.replicate a false ++ tail) .free).length = (a + 1) * C ∧
    (Rule30MaskedForkRate.words (List.replicate a false ++ tail) .black).length = C := by
  induction a with
  | zero => simp [hfree, hblack]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    constructor
    · simp only [Rule30MaskedForkRate.words, Rule30MaskedForkRate.addBit,
        List.length_append, List.length_map, ih.1, ih.2]
      rw [show (a + 1 + 1) * C = (a + 1) * C + C from Nat.succ_mul (a + 1) C]
    · simp only [Rule30MaskedForkRate.words, Rule30MaskedForkRate.addBit,
        List.length_map, ih.2]

private theorem multiPulseWord_len (pulses : List (Nat × Nat)) :
    (Rule30MaskedForkRate.words (multiPulseWord pulses) .free).length =
      pulses.foldr (fun ab acc => (ab.1 + 1) * acc) 1 := by
  induction pulses with
  | nil => simp [multiPulseWord, Rule30MaskedForkRate.words]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [multiPulseWord, List.foldr_cons, List.append_assoc]
    have ht := words_rep_true_ge2_len b (multiPulseWord rest)
    have hf := words_rep_false_len_const a
      (List.replicate (b + 2) true ++ multiPulseWord rest)
      (Rule30MaskedForkRate.words (multiPulseWord rest) .free).length
      (ht .free) (ht .black)
    rw [hf.1, ih]

private theorem multiPulseWord_ends_double_true (pulses : List (Nat × Nat))
    (hne : pulses ≠ []) :
    ∃ u : List Bool, multiPulseWord pulses = u ++ [true, true] := by
  induction pulses with
  | nil => exact absurd rfl hne
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    cases rest with
    | nil =>
      refine ⟨List.replicate a false ++ List.replicate b true, ?_⟩
      simp only [multiPulseWord, List.append_nil, List.append_assoc]
      congr 1
      have hrep : List.replicate (b + 2) true = List.replicate b true ++ [true, true] := by
        rw [← List.replicate_append_replicate]
        rfl
      exact hrep
    | cons hd tl =>
      obtain ⟨u, hu⟩ := ih (by simp)
      refine ⟨List.replicate a false ++ List.replicate (b + 2) true ++ u, ?_⟩
      change List.replicate a false ++ List.replicate (b + 2) true ++
          multiPulseWord (hd :: tl) = _
      rw [hu]
      simp only [List.append_assoc]

private theorem words_rep_false_before_true (a : Nat) (tail : List Bool) :
    let F := (Rule30MaskedForkRate.words tail .free).length
    let W := (Rule30MaskedForkRate.words tail .white).length
    (Rule30MaskedForkRate.words (List.replicate a false ++ true :: tail) .free).length =
      F + a * W ∧
    (Rule30MaskedForkRate.words (List.replicate a false ++ true :: tail) .white).length =
      match a with | 0 => F | a' + 1 => F + a' * W := by
  induction a with
  | zero =>
    simp [Rule30MaskedForkRate.words, Rule30MaskedForkRate.addBit]
  | succ a ih =>
    have hblk : ∀ n,
        (Rule30MaskedForkRate.words (List.replicate n false ++ true :: tail) .black).length =
          (Rule30MaskedForkRate.words tail .white).length := by
      intro n
      induction n with
      | zero => simp [Rule30MaskedForkRate.words, Rule30MaskedForkRate.addBit]
      | succ n ihn =>
        rw [List.replicate_succ, List.cons_append]
        simp [Rule30MaskedForkRate.words, Rule30MaskedForkRate.addBit, ihn]
    rw [List.replicate_succ, List.cons_append]
    constructor
    · simp only [Rule30MaskedForkRate.words, Rule30MaskedForkRate.addBit,
        List.length_append, List.length_map, ih.1, hblk a]
      rw [Nat.succ_mul]
      omega
    · simp only [Rule30MaskedForkRate.words, Rule30MaskedForkRate.addBit, List.length_map, ih.1]

private theorem words_odd_black_eq_metallic (a k : Nat) :
    (Rule30MaskedForkRate.words (repWord k (List.replicate a false ++ [true])) .free).length =
      Rule30OddBlackMetallicCapacity.metallicCount a k := by
  let blk := List.replicate a false ++ [true]
  cases a with
  | zero =>
    have hmc : ∀ n, Rule30OddBlackMetallicCapacity.metallicCount 0 n = 1 ∧
        Rule30OddBlackMetallicCapacity.metallicCount 0 (n + 1) = 1 := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih => exact ⟨ih.2, by simp [Rule30OddBlackMetallicCapacity.metallicCount, ih.1]⟩
    have hlen : ∀ n, (Rule30MaskedForkRate.words (repWord n blk) .free).length = 1 := by
      intro n
      induction n with
      | zero => simp [repWord, Rule30MaskedForkRate.words]
      | succ n ih =>
        have hstep := (words_rep_false_before_true 0 (repWord n blk)).1
        rw [Nat.zero_mul, Nat.add_zero] at hstep
        simpa [blk, repWord] using hstep.trans ih
    rw [hlen k, (hmc k).1]
  | succ a' =>
    have hpair : ∀ n,
        (Rule30MaskedForkRate.words (repWord n blk) .free).length =
          Rule30OddBlackMetallicCapacity.metallicCount (a' + 1) n ∧
        (Rule30MaskedForkRate.words (repWord (n + 1) blk) .free).length =
          Rule30OddBlackMetallicCapacity.metallicCount (a' + 1) (n + 1) ∧
        (Rule30MaskedForkRate.words (repWord (n + 1) blk) .white).length =
          (Rule30MaskedForkRate.words (repWord n blk) .free).length +
            a' * (Rule30MaskedForkRate.words (repWord n blk) .white).length := by
      intro n
      induction n with
      | zero =>
        have h0 : (Rule30MaskedForkRate.words (repWord 0 blk) .free).length = 1 := rfl
        have hw0 : (Rule30MaskedForkRate.words (repWord 0 blk) .white).length = 1 := rfl
        have h1 := words_rep_false_before_true (a' + 1) (repWord 0 blk)
        have hrep1 : repWord 1 blk = List.replicate (a' + 1) false ++ true :: repWord 0 blk := by
          simp [repWord, blk]
        refine ⟨h0, ?_, ?_⟩
        · rw [hrep1, h1.1, h0, hw0]
          simp [Rule30OddBlackMetallicCapacity.metallicCount]
          omega
        · rw [hrep1, h1.2, h0, hw0]
      | succ n ih =>
        have hstep := words_rep_false_before_true (a' + 1) (repWord (n + 1) blk)
        have hrep : repWord (n + 2) blk =
            List.replicate (a' + 1) false ++ true :: repWord (n + 1) blk := by
          simp [repWord, blk, List.append_assoc]
        have hprev := (words_rep_false_before_true (a' + 1) (repWord n blk)).1
        have hrep1 : repWord (n + 1) blk =
            List.replicate (a' + 1) false ++ true :: repWord n blk := by
          simp [repWord, blk, List.append_assoc]
        refine ⟨ih.2.1, ?_, ?_⟩
        · rw [hrep, hstep.1, ih.2.2]
          change _ = Rule30OddBlackMetallicCapacity.metallicCount (a' + 1) (n + 2)
          simp only [Rule30OddBlackMetallicCapacity.metallicCount, ← ih.2.1, ← ih.1]
          rw [hrep1, hprev]
          have hdist :
              (a' + 1) * ((Rule30MaskedForkRate.words (repWord n blk) .free).length +
                a' * (Rule30MaskedForkRate.words (repWord n blk) .white).length) =
              (a' + 1) * (Rule30MaskedForkRate.words (repWord n blk) .free).length +
                (a' + 1) * (a' * (Rule30MaskedForkRate.words (repWord n blk) .white).length) :=
            Nat.mul_add ..
          have hdist2 :
              (a' + 1) * ((Rule30MaskedForkRate.words (repWord n blk) .free).length +
                (a' + 1) * (Rule30MaskedForkRate.words (repWord n blk) .white).length) =
              (a' + 1) * (Rule30MaskedForkRate.words (repWord n blk) .free).length +
                (a' + 1) * ((a' + 1) * (Rule30MaskedForkRate.words (repWord n blk) .white).length) :=
            Nat.mul_add ..
          have hsplit :
              (a' + 1) * ((a' + 1) * (Rule30MaskedForkRate.words (repWord n blk) .white).length) =
              (a' + 1) * (Rule30MaskedForkRate.words (repWord n blk) .white).length +
                (a' + 1) * (a' * (Rule30MaskedForkRate.words (repWord n blk) .white).length) := by
            rw [← Nat.mul_assoc (a' + 1) (a' + 1), Nat.mul_succ (a' + 1) a', Nat.add_mul,
              Nat.mul_assoc]
            omega
          rw [hdist, hdist2, hsplit]
          omega
        · rw [hrep, hstep.2]
    exact (hpair k).1

/-- Exact counts of `Rule30MaskedForkRate.words` on repeated multi-pulse double-black clocks
`(0^a_i 1^(b_i + 2))^k` and repeated odd-black clocks `(0^a 1)^k`. -/
theorem words_multiPulse_exact_and_metallic :
    (∀ (pulses : List (Nat × Nat)) (k : Nat),
      (Rule30MaskedForkRate.words (repWord k (multiPulseWord pulses)) .free).length =
        (pulses.foldr (fun ab acc => (ab.1 + 1) * acc) 1) ^ k) ∧
    (∀ (a k : Nat),
      (Rule30MaskedForkRate.words (repWord k (List.replicate a false ++ [true])) .free).length =
        Rule30OddBlackMetallicCapacity.metallicCount a k) := by
  refine ⟨?_, words_odd_black_eq_metallic⟩
  intro pulses k
  by_cases hne : pulses = []
  · subst hne
    have hrep0 : ∀ n, repWord n [] = [] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [repWord, ih]
    simp [multiPulseWord, hrep0 k, Rule30MaskedForkRate.words]
  · obtain ⟨u, hu⟩ := multiPulseWord_ends_double_true pulses hne
    have hlen := multiPulseWord_len pulses
    rw [hu] at hlen ⊢
    rw [words_rep_double_true_len, hlen]

/-! ### Compatibility with `Rule30PastSwap.PastFork` and finite-configuration forks -/

/-- On the single-seed orbit at column `0`, `ConfigPastFork` agrees with `Rule30PastSwap.PastFork`
for every positive agreement width `K`. -/
theorem configPastFork_seed_iff_pastFork {K i j : Nat} (hK : 1 ≤ K) :
    ConfigPastFork seed 0 K i j ↔ Rule30PastSwap.PastFork K i j := by
  have hs (t : Nat) : evol seed t = cell t := funext (evol_seed t)
  unfold ConfigPastFork Rule30PastSwap.PastFork Rule30PastSwap.mask Rule30FiniteMaskedJen.orCol
  simp only [hs, show (0 : Int) + 1 = 1 by decide, show (0 : Int) - 1 = -1 by decide,
    show (0 : Int) - 2 = -2 by decide, show (0 : Int) - (K : Int) = -(K : Int) by omega]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    exact ⟨h0, h1, h2, h3, h4 hK, h5, h6⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    exact ⟨h0, h1, h2, h3, fun _ => h4, h5, h6⟩

private theorem xor_cancel_left {c u v : Bool} (h : xor c u = xor c v) : u = v := by
  cases c <;> cases u <;> cases v <;> simp_all

private theorem evol_shift (x : Int → Bool) (p : Int) :
    ∀ (t : Nat) (q : Int), evol (fun z => x (z + p)) t q = evol x t (q + p)
  | 0, _ => rfl
  | t + 1, q => by
    simp only [evol]
    rw [evol_shift x p t (q - 1), evol_shift x p t q, evol_shift x p t (q + 1)]
    congr 2 <;> omega

private theorem segment_eq_of_forall {f g : Nat → Bool} {t n : Nat}
    (h : ∀ a < n, f (t + a) = g (t + a)) :
    Rule30Certificates.HorizontalDiversity.segment f t n =
      Rule30Certificates.HorizontalDiversity.segment g t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [Rule30Certificates.HorizontalDiversity.segment, List.cons.injEq]
    refine ⟨by simpa using h 0 (by omega), ih ?_⟩
    intro a ha
    have := h (a + 1) (by omega)
    rwa [show t + (a + 1) = t + 1 + a by omega] at this

private theorem segment_eq_shift {f : Nat → Bool} {t₁ t₂ n : Nat}
    (h : ∀ a < n, f (t₁ + a) = f (t₂ + a)) :
    Rule30Certificates.HorizontalDiversity.segment f t₁ n =
      Rule30Certificates.HorizontalDiversity.segment f t₂ n := by
  induction n generalizing t₁ t₂ with
  | zero => rfl
  | succ n ih =>
    simp only [Rule30Certificates.HorizontalDiversity.segment, List.cons.injEq]
    refine ⟨by simpa using h 0 (by omega), ih ?_⟩
    intro a ha
    have := h (a + 1) (by omega)
    rwa [show t₁ + (a + 1) = t₁ + 1 + a by omega, show t₂ + (a + 1) = t₂ + 1 + a by omega] at this

private theorem segment_at {f : Nat → Bool} {t₁ t₂ n : Nat}
    (heq : Rule30Certificates.HorizontalDiversity.segment f t₁ n =
      Rule30Certificates.HorizontalDiversity.segment f t₂ n)
    (a : Nat) (ha : a < n) : f (t₁ + a) = f (t₂ + a) := by
  induction n generalizing t₁ t₂ a with
  | zero => omega
  | succ n ih =>
    have hc := List.cons.inj heq
    cases a with
    | zero => simpa using hc.1
    | succ a =>
      have := ih hc.2 a (by omega)
      rwa [show t₁ + 1 + a = t₁ + (a + 1) by omega,
        show t₂ + 1 + a = t₂ + (a + 1) by omega] at this

private theorem segment_masked_eq_catalog (f : Nat → Bool) (t n : Nat) :
    Rule30MaskedForkRate.segment f t n =
      Rule30Certificates.HorizontalDiversity.segment f t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [Rule30MaskedForkRate.segment, Rule30Certificates.HorizontalDiversity.segment, ih]

private theorem covers_maskedForkRate :
    Rule30HorizontalDiversity.Covers (fun c => Rule30MaskedForkRate.words c .free) := by
  intro x t n
  rw [← segment_masked_eq_catalog, ← segment_masked_eq_catalog]
  exact Rule30MaskedForkRate.observations_mem x t n .free trivial

private theorem last_diff (f : Nat → Bool) (u d n : Nat) (h : f u ≠ f (u + d)) :
    ∃ i, u ≤ i ∧ i ≤ u + n ∧ f i ≠ f (i + d) ∧
      ∀ t, i < t → t ≤ u + n → f t = f (t + d) := by
  induction n with
  | zero => exact ⟨u, by omega, by omega, h, by omega⟩
  | succ n ih =>
    by_cases e : f (u + (n + 1)) = f (u + (n + 1) + d)
    · obtain ⟨i, hi, hle, hne, hrest⟩ := ih
      refine ⟨i, hi, by omega, hne, fun t ht hend => ?_⟩
      by_cases hsmall : t ≤ u + n
      · exact hrest t ht hsmall
      · simpa only [show t = u + (n + 1) by omega] using e
    · exact ⟨u + (n + 1), by omega, by omega, e, by omega⟩

private theorem periodic_eq_of_mod_eq {f : Nat → Bool} {T P : Nat} (_hP : 0 < P)
    (hper : ∀ t, T ≤ t → f (t + P) = f t) {a b : Nat} (ha : T ≤ a) (hb : T ≤ b)
    (hmod : a % P = b % P) : f a = f b := by
  have hle : a ≤ b ∨ b ≤ a := Nat.le_total a b
  rcases hle with hab | hba
  · have hdvd : P ∣ b - a := by
      have hae := Nat.mod_add_div a P
      have hbe := Nat.mod_add_div b P
      refine ⟨b / P - a / P, ?_⟩
      have hdiv : a / P ≤ b / P := Nat.div_le_div_right hab
      have hmul : P * (b / P - a / P) = P * (b / P) - P * (a / P) := Nat.mul_sub_left_distrib ..
      omega
    obtain ⟨m, hm⟩ := hdvd
    have := periodic_mul hper m a ha
    rw [show a + m * P = b by rw [Nat.mul_comm]; omega] at this
    exact this.symm
  · have hdvd : P ∣ a - b := by
      have hae := Nat.mod_add_div a P
      have hbe := Nat.mod_add_div b P
      refine ⟨a / P - b / P, ?_⟩
      have hdiv : b / P ≤ a / P := Nat.div_le_div_right hba
      have hmul : P * (a / P - b / P) = P * (a / P) - P * (b / P) := Nat.mul_sub_left_distrib ..
      omega
    obtain ⟨m, hm⟩ := hdvd
    have := periodic_mul hper m b hb
    rw [show b + m * P = a by rw [Nat.mul_comm]; omega] at this
    exact this

private theorem fork_of_aligned_mask_collision
    {x : Int → Bool} {lo p : Int}
    (hlo : x lo = true) (hzero : ∀ q, q < lo → x q = false) (hlop : lo ≤ p)
    {T P : Nat} (hP : 0 < P)
    (hper : ∀ t, T ≤ t → evol x (t + P) p = evol x t p)
    {M K Q r C : Nat} (hM : T ≤ M) (hQ : 0 < Q)
    (hcoll : ∃ u v, u < v ∧ v ≤ C ∧
      ∀ a < K,
        Rule30FiniteMaskedJen.orCol x p
          (2 * M + (p - lo).toNat + r + (P * Q) * C + (P * Q) * u + 1 + a) =
        Rule30FiniteMaskedJen.orCol x p
          (2 * M + (p - lo).toNat + r + (P * Q) * C + (P * Q) * v + 1 + a)) :
    ∃ i j, M ≤ i ∧ i < j ∧ P * Q ∣ j - i ∧
      j ≤ 2 * M + (p - lo).toNat + r + 2 * ((P * Q) * C) ∧
      (∀ s, evol x (i + s) p = evol x (j + s) p) ∧ ConfigPastFork x p K i j := by
  let D := (p - lo).toNat
  let S := P * Q
  let age := fun n : Nat => 2 * M + D + r + S * C + S * n + 1
  obtain ⟨u, v, huv, hvC, hsame⟩ := hcoll
  let d := S * (v - u)
  have hS : 0 < S := Nat.mul_pos hP hQ
  have hd : 0 < d := Nat.mul_pos hS (by omega)
  have hdvd : S ∣ d := Nat.dvd_mul_right S (v - u)
  have hPd : P ∣ d := Nat.dvd_trans (Nat.dvd_mul_right P Q) hdvd
  have hadd : age u + d = age v := by
    dsimp only [age, d]
    have : S * u + S * (v - u) = S * v := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  have hcent : ∀ t, M ≤ t → evol x (t + d) p = evol x t p := by
    intro t ht
    obtain ⟨m, hm⟩ := hPd
    rw [hm, Nat.mul_comm P m]
    exact periodic_mul (f := fun t => evol x t p) hper m t (by omega)
  have hearlier : ∃ z, z < M + D + d ∧
      Rule30FiniteMaskedJen.orCol x p (M + z) ≠
        Rule30FiniteMaskedJen.orCol x p (M + z + d) := by
    apply Classical.byContradiction
    intro hnone
    apply Rule30FiniteMaskedJen.window_jen_col hlo hzero (i := p)
      (t₁ := M) (t₂ := M + d) (M + d + D) (by omega) (by dsimp [D]; omega)
    · intro s _
      rw [show M + d + s = (M + s) + d by omega]
      exact (hcent (M + s) (by omega)).symm
    · intro s hs
      rw [show M + d + s = (M + s) + d by omega]
      exact Classical.byContradiction fun hne => hnone ⟨s, by omega, hne⟩
  obtain ⟨z, hz, hne⟩ := hearlier
  have hdC : d ≤ S * C := by
    have : v - u ≤ C := by omega
    exact Nat.mul_le_mul_left S this
  have haz : M + z ≤ age u - 1 := by
    dsimp only [age]
    omega
  obtain ⟨i, hlo_i, hhi_i, hdiff, hrest⟩ :=
    last_diff (Rule30FiniteMaskedJen.orCol x p) (M + z) d (age u - 1 - (M + z)) hne
  have hend : M + z + (age u - 1 - (M + z)) = age u - 1 := by omega
  rw [hend] at hhi_i hrest
  let j := i + d
  have hage_pos : 1 ≤ age u := by dsimp only [age]; omega
  have hj_bound : j ≤ 2 * M + D + r + 2 * (S * C) := by
    have hvSC : S * v ≤ S * C := Nat.mul_le_mul_left S hvC
    calc
      j = i + d := rfl
      _ ≤ (age u - 1) + d := Nat.add_le_add_right hhi_i d
      _ = age v - 1 := by omega
      _ = 2 * M + D + r + S * C + S * v := by dsimp only [age]; omega
      _ ≤ 2 * M + D + r + 2 * (S * C) := by omega
  have hce : ∀ s, evol x (i + s) p = evol x (j + s) p := by
    intro s
    dsimp only [j]
    rw [show i + d + s = (i + s) + d by omega]
    exact (hcent (i + s) (by omega)).symm
  have hc0 : evol x i p = evol x j p := by simpa using hce 0
  have hwi : evol x i p = false := by
    cases hval : evol x i p
    · rfl
    · have hval' : evol x (i + d) p = true := (hc0.symm.trans hval)
      exact False.elim (hdiff (by simp [Rule30FiniteMaskedJen.orCol, hval, hval']))
  have hwj : evol x j p = false := hc0.symm.trans hwi
  have hdr : evol x i (p + 1) ≠ evol x j (p + 1) := by
    have hwj' : evol x (i + d) p = false := hwj
    simpa [Rule30FiniteMaskedJen.orCol, hwi, hwj'] using hdiff
  have hfut : ∀ a < K,
      Rule30FiniteMaskedJen.orCol x p (i + 1 + a) =
        Rule30FiniteMaskedJen.orCol x p (j + 1 + a) := by
    intro a ha
    by_cases hlt : i + 1 + a < age u
    · dsimp only [j]
      rw [show i + d + 1 + a = (i + 1 + a) + d by omega]
      exact hrest (i + 1 + a) (by omega) (by omega)
    · let b := i + 1 + a - age u
      have hb : b < K := by dsimp [b]; omega
      have heq := hsame b hb
      have e1 : 2 * M + (p - lo).toNat + r + (P * Q) * C + (P * Q) * u + 1 + b = i + 1 + a := by
        dsimp only [b, age, D, S] at *; omega
      have e2 : 2 * M + (p - lo).toNat + r + (P * Q) * C + (P * Q) * v + 1 + b = j + 1 + a := by
        have hstep : age v + b = j + 1 + a := by
          dsimp only [j, b]
          omega
        simpa only [age, D, S] using hstep
      rwa [e1, e2] at heq
  have hagree : Rule30LateObservation.Agree (evol x (i + 1)) (evol x (j + 1))
      (p - (K : Int)) p := by
    intro q hql hqr
    let k := (p - q).toNat
    have hq : q = p - (k : Int) := by dsimp [k]; omega
    rw [hq]
    have hdet := (Rule30FiniteMaskedJen.determine x (t₁ := i + 1) (t₂ := j + 1) (i := p) K
      (fun s _ => by
        rw [show i + 1 + s = i + (1 + s) by omega, show j + 1 + s = j + (1 + s) by omega]
        exact hce (1 + s))
      hfut k 0 (by omega)).1
    simpa only [Nat.add_zero] using hdet
  have hd1 : evol x i (p - 1) ≠ evol x j (p - 1) := by
    rw [Rule30FiniteMaskedJen.evol_left' x i p, Rule30FiniteMaskedJen.evol_left' x j p,
      show evol x (i + 1) p = evol x (j + 1) p by simpa using hce 1]
    intro heq
    exact hdiff (xor_cancel_left heq)
  have hd2 : 1 ≤ K → evol x i (p - 2) ≠ evol x j (p - 2) := by
    intro hK
    have hmid : evol x (i + 1) (p - 1) = evol x (j + 1) (p - 1) :=
      hagree (p - 1) (by omega) (by omega)
    rw [show p - 2 = (p - 1) - 1 by omega,
      Rule30FiniteMaskedJen.evol_left' x i (p - 1),
      Rule30FiniteMaskedJen.evol_left' x j (p - 1), hmid]
    unfold Rule30FiniteMaskedJen.orCol
    rw [show (p - 1) + 1 = p by omega, hwi, hwj]
    intro heq
    apply hd1
    cases evol x (j + 1) (p - 1) <;>
      cases evol x i (p - 1) <;>
      cases evol x j (p - 1) <;> simp_all
  exact ⟨i, j, by omega, by dsimp [j]; omega, by simpa [j] using hdvd, hj_bound, hce,
    hwi, hwj, hdr, hd1, hd2, hfut, hagree⟩

/-- Phase-aligned fork horizon bound for any masked-observation channel covering all evolutions
with a periodic column `p` east of a leftmost black cell `lo`, using any reference age `t0 ≥ T`. -/
theorem finite_channel_phase_fork
    {x : Int → Bool} {lo p : Int}
    (hlo : x lo = true) (hzero : ∀ q, q < lo → x q = false) (hlop : lo ≤ p)
    (cand : List Bool → List (List Bool)) (hcovers : Rule30HorizontalDiversity.Covers cand)
    {T P : Nat} (hP : 0 < P)
    (hper : ∀ t, T ≤ t → evol x (t + P) p = evol x t p)
    (M K Q t0 : Nat) (hM : T ≤ M) (hQ : 0 < Q) (ht0 : T ≤ t0) :
    let D := (p - lo).toNat
    let C := (cand (Rule30Certificates.HorizontalDiversity.segment
      (fun t => evol x t p) t0 K)).length
    ∃ i j, M ≤ i ∧ i < j ∧ P * Q ∣ j - i ∧
      j ≤ 2 * M + D + (P - 1) + 2 * ((P * Q) * C) ∧
      (∀ s, evol x (i + s) p = evol x (j + s) p) ∧ ConfigPastFork x p K i j := by
  let D := (p - lo).toNat
  let B0 := 2 * M + D + 1
  let r := (t0 % P + P - B0 % P) % P
  have hr : r < P := Nat.mod_lt _ hP
  have hBmod : (B0 + r) % P = t0 % P := by
    have hb : B0 % P < P := Nat.mod_lt _ hP
    have ht : t0 % P < P := Nat.mod_lt _ hP
    dsimp only [r]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hbmod_le : B0 % P ≤ B0 := Nat.mod_le B0 P
    have heq : B0 + (t0 % P + P - B0 % P) = t0 % P + P + (B0 - B0 % P) := by omega
    rw [heq, show B0 - B0 % P = P * (B0 / P) by have := Nat.mod_add_div B0 P; omega]
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.add_mod_right,
      Nat.mod_eq_of_lt ht]
  let S := P * Q
  let cWord := Rule30Certificates.HorizontalDiversity.segment (fun t => evol x t p) t0 K
  let C := (cand cWord).length
  let age := fun n : Nat => 2 * M + D + r + S * C + S * n + 1
  let key := fun n : Nat =>
    Rule30Certificates.HorizontalDiversity.segment (Rule30FiniteMaskedJen.orCol x p) (age n) K
  have hmem : ∀ n, key n ∈ cand cWord := by
    intro n
    have hseg : Rule30Certificates.HorizontalDiversity.segment (fun t => evol x t p) (age n) K =
        cWord := by
      apply segment_eq_shift
      intro a _
      apply periodic_eq_of_mod_eq (f := fun t => evol x t p) hP hper
        (by dsimp [age]; omega) (by omega)
      have hage_mod : age n % P = t0 % P := by
        have hage_eq : age n = (B0 + r) + (Q * (C + n)) * P := by
          dsimp only [age, B0, S]
          have : P * Q * C + P * Q * n = Q * (C + n) * P := by
            rw [← Nat.mul_add, Nat.mul_assoc, Nat.mul_comm P (Q * (C + n))]
          omega
        rw [hage_eq, Nat.add_mul_mod_self_right, hBmod]
      rw [Nat.add_mod, hage_mod, ← Nat.add_mod]
    have hcov := hcovers (fun z => x (z + p)) (age n) K
    have hc_eq : Rule30Certificates.HorizontalDiversity.segment
        (fun k => evol (fun z => x (z + p)) k 0) (age n) K = cWord := by
      rw [← hseg]
      apply segment_eq_of_forall
      intro a _
      simpa using evol_shift x p (age n + a) 0
    have ho_eq : Rule30Certificates.HorizontalDiversity.segment
        (fun k => evol (fun z => x (z + p)) k 0 || evol (fun z => x (z + p)) k 1) (age n) K =
        key n := by
      apply segment_eq_of_forall
      intro a _
      unfold Rule30FiniteMaskedJen.orCol
      rw [evol_shift x p (age n + a) 0, evol_shift x p (age n + a) 1,
        Int.zero_add, show (1 : Int) + p = p + 1 by omega]
    rw [hc_eq, ho_eq] at hcov
    exact hcov
  obtain ⟨u, v, huv, hvC, heq⟩ := Rule30ZeroBoundaryBarriers.pigeonhole_gen (cand cWord) key hmem
  have hcoll : ∃ u v, u < v ∧ v ≤ C ∧
      ∀ a < K,
        Rule30FiniteMaskedJen.orCol x p
          (2 * M + D + r + S * C + S * u + 1 + a) =
        Rule30FiniteMaskedJen.orCol x p
          (2 * M + D + r + S * C + S * v + 1 + a) :=
    ⟨u, v, huv, hvC, fun a ha => segment_at heq a ha⟩
  obtain ⟨i, j, hMi, hij, hdvd, hjb, hce, hfork⟩ :=
    fork_of_aligned_mask_collision hlo hzero hlop hP hper hM hQ hcoll
  have hr_le : r ≤ P - 1 := by omega
  have hjb' : j ≤ 2 * M + D + (P - 1) + 2 * (S * C) := by
    calc
      j ≤ 2 * M + D + r + 2 * (S * C) := hjb
      _ ≤ 2 * M + D + (P - 1) + 2 * (S * C) := by omega
  exact ⟨i, j, hMi, hij, hdvd, hjb', hce, hfork⟩

/-- Finite-configuration fork horizon bound for any masked-observation channel at the default
phase `2 * M + (p - lo).toNat + 1`, with zero phase-alignment overhead. -/
theorem finite_channel_fork
    {x : Int → Bool} {lo p : Int}
    (hlo : x lo = true) (hzero : ∀ q, q < lo → x q = false) (hlop : lo ≤ p)
    (cand : List Bool → List (List Bool)) (hcovers : Rule30HorizontalDiversity.Covers cand)
    {T P : Nat} (hP : 0 < P)
    (hper : ∀ t, T ≤ t → evol x (t + P) p = evol x t p)
    (M K Q : Nat) (hM : T ≤ M) (hQ : 0 < Q) :
    let D := (p - lo).toNat
    let C := (cand (Rule30Certificates.HorizontalDiversity.segment
      (fun t => evol x t p) (2 * M + D + 1) K)).length
    ∃ i j, M ≤ i ∧ i < j ∧ P * Q ∣ j - i ∧
      j ≤ 2 * M + D + 2 * ((P * Q) * C) ∧
      (∀ s, evol x (i + s) p = evol x (j + s) p) ∧ ConfigPastFork x p K i j := by
  let D := (p - lo).toNat
  let t0 := 2 * M + D + 1
  let S := P * Q
  let cWord := Rule30Certificates.HorizontalDiversity.segment (fun t => evol x t p) t0 K
  let C := (cand cWord).length
  let age := fun n : Nat => 2 * M + D + 0 + S * C + S * n + 1
  let key := fun n : Nat =>
    Rule30Certificates.HorizontalDiversity.segment (Rule30FiniteMaskedJen.orCol x p) (age n) K
  have hmem : ∀ n, key n ∈ cand cWord := by
    intro n
    have hseg : Rule30Certificates.HorizontalDiversity.segment (fun t => evol x t p) (age n) K =
        cWord := by
      apply segment_eq_shift
      intro a _
      have hage_eq : age n + a = (t0 + a) + (Q * (C + n)) * P := by
        dsimp only [age, t0, S]
        have : P * Q * C + P * Q * n = Q * (C + n) * P := by
          rw [← Nat.mul_add, Nat.mul_assoc, Nat.mul_comm P (Q * (C + n))]
        omega
      rw [hage_eq]
      exact periodic_mul (f := fun t => evol x t p) hper (Q * (C + n)) (t0 + a) (by dsimp [t0]; omega)
    have hcov := hcovers (fun z => x (z + p)) (age n) K
    have hc_eq : Rule30Certificates.HorizontalDiversity.segment
        (fun k => evol (fun z => x (z + p)) k 0) (age n) K = cWord := by
      rw [← hseg]
      apply segment_eq_of_forall
      intro a _
      simpa using evol_shift x p (age n + a) 0
    have ho_eq : Rule30Certificates.HorizontalDiversity.segment
        (fun k => evol (fun z => x (z + p)) k 0 || evol (fun z => x (z + p)) k 1) (age n) K =
        key n := by
      apply segment_eq_of_forall
      intro a _
      unfold Rule30FiniteMaskedJen.orCol
      rw [evol_shift x p (age n + a) 0, evol_shift x p (age n + a) 1,
        Int.zero_add, show (1 : Int) + p = p + 1 by omega]
    rw [hc_eq, ho_eq] at hcov
    exact hcov
  obtain ⟨u, v, huv, hvC, heq⟩ := Rule30ZeroBoundaryBarriers.pigeonhole_gen (cand cWord) key hmem
  obtain ⟨i, j, hMi, hij, hdvd, hjb, hce, hfork⟩ :=
    fork_of_aligned_mask_collision hlo hzero hlop hP hper hM hQ
      (r := 0) (C := C) ⟨u, v, huv, hvC, fun a ha => segment_at heq a ha⟩
  exact ⟨i, j, hMi, hij, hdvd, by simpa using hjb, hce, hfork⟩

private theorem segment_getD_mod (w : List Bool) (f : Nat → Bool) (T0 : Nat)
    (hP : 0 < w.length) (hf : ∀ t, f (T0 + t) = w.getD (t % w.length) false) :
    ∀ k, Rule30Certificates.HorizontalDiversity.segment f T0 (k * w.length) = repWord k w := by
  have hblk (start : Nat) (hmod : (start - T0) % w.length = 0) (hle : T0 ≤ start) :
      Rule30Certificates.HorizontalDiversity.segment f start w.length = w := by
    have haux (j : Nat) (hj : j ≤ w.length) :
        Rule30Certificates.HorizontalDiversity.segment f (start + (w.length - j)) j =
          w.drop (w.length - j) := by
      induction j with
      | zero => simp [Rule30Certificates.HorizontalDiversity.segment]
      | succ j ih =>
        have hidx : w.length - (j + 1) < w.length := by omega
        have hhead : f (start + (w.length - (j + 1))) = w[w.length - (j + 1)] := by
          have heq : start + (w.length - (j + 1)) = T0 + ((start - T0) + (w.length - (j + 1))) := by
            omega
          rw [heq, hf, Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
            Option.getD_some]
        rw [Rule30Certificates.HorizontalDiversity.segment, hhead,
          show start + (w.length - (j + 1)) + 1 = start + (w.length - j) by omega,
          ih (by omega), List.drop_eq_getElem_cons hidx,
          show w.length - (j + 1) + 1 = w.length - j by omega]
    simpa using haux w.length (Nat.le_refl _)
  have happ (s m n : Nat) :
      Rule30Certificates.HorizontalDiversity.segment f s (m + n) =
        Rule30Certificates.HorizontalDiversity.segment f s m ++
          Rule30Certificates.HorizontalDiversity.segment f (s + m) n := by
    induction m generalizing s with
    | zero => simp [Rule30Certificates.HorizontalDiversity.segment]
    | succ m ih =>
      rw [show m + 1 + n = (m + n) + 1 by omega,
        Rule30Certificates.HorizontalDiversity.segment,
        Rule30Certificates.HorizontalDiversity.segment,
        List.cons_append, ih (s + 1), show s + 1 + m = s + (m + 1) by omega]
  have hrep (k s : Nat) (hle : T0 ≤ s) (hmod : (s - T0) % w.length = 0) :
      Rule30Certificates.HorizontalDiversity.segment f s (k * w.length) = repWord k w := by
    induction k generalizing s with
    | zero => simp [Rule30Certificates.HorizontalDiversity.segment, repWord]
    | succ k ih =>
      rw [show (k + 1) * w.length = w.length + k * w.length by rw [Nat.succ_mul]; omega,
        happ, hblk s hmod hle, repWord]
      congr 1
      apply ih (s + w.length) (by omega)
      rw [show s + w.length - T0 = (s - T0) + w.length by omega, Nat.add_mod_right, hmod]
  intro k
  exact hrep k T0 (Nat.le_refl _) (by simp)

private theorem multiPulseWord_length_pos {pulses : List (Nat × Nat)} (hne : pulses ≠ []) :
    0 < (multiPulseWord pulses).length := by
  cases pulses with
  | nil => exact absurd rfl hne
  | cons ab rest =>
    rcases ab with ⟨a, b⟩
    simp [multiPulseWord]
    omega

/-- Fork horizon bound for a periodic column repeating a nonempty list of pulses of white runs
followed by runs of at least two black ticks, with exact exponential count `(∏ (a_i + 1))^k`. -/
theorem double_black_multiPulse_fork
    {x : Int → Bool} {lo p : Int}
    (hlo : x lo = true) (hzero : ∀ q, q < lo → x q = false) (hlop : lo ≤ p)
    (pulses : List (Nat × Nat)) (hpulses : pulses ≠ []) (T0 : Nat)
    (hclock : ∀ t, evol x (T0 + t) p =
      (multiPulseWord pulses).getD (t % (multiPulseWord pulses).length) false)
    (M Q k : Nat) (hM : T0 ≤ M) (hQ : 0 < Q) :
    let w := multiPulseWord pulses
    let P := w.length
    let D := (p - lo).toNat
    let B := pulses.foldr (fun ab acc => (ab.1 + 1) * acc) 1
    ∃ i j, M ≤ i ∧ i < j ∧ P * Q ∣ j - i ∧
      j ≤ 2 * M + D + (P - 1) + 2 * ((P * Q) * B ^ k) ∧
      (∀ s, evol x (i + s) p = evol x (j + s) p) ∧ ConfigPastFork x p (k * P) i j := by
  let w := multiPulseWord pulses
  let P := w.length
  have hP : 0 < P := multiPulseWord_length_pos hpulses
  have hper : ∀ t, T0 ≤ t → evol x (t + P) p = evol x t p := by
    intro t ht
    rw [show t + P = T0 + ((t - T0) + P) by omega, hclock, Nat.add_mod_right,
      ← hclock (t - T0), show T0 + (t - T0) = t by omega]
  have hseg : Rule30Certificates.HorizontalDiversity.segment (fun t => evol x t p) T0 (k * P) =
      repWord k w :=
    segment_getD_mod w (fun t => evol x t p) T0 hP hclock k
  have hlen := (words_multiPulse_exact_and_metallic.1 pulses k)
  obtain ⟨i, j, hMi, hij, hdvd, hjb, hce, hfork⟩ :=
    finite_channel_phase_fork hlo hzero hlop
      (fun c => Rule30MaskedForkRate.words c .free) covers_maskedForkRate
      hP hper M (k * P) Q T0 hM hQ (Nat.le_refl _)
  rw [hseg, hlen] at hjb
  exact ⟨i, j, hMi, hij, hdvd, hjb, hce, hfork⟩

/-- Fork horizon bound for a periodic odd-black column `(0^a 1^(2 * m + 1))^∞`, improving the
count factor from `2^(k * P / 2)` to `Rule30OddBlackMetallicCapacity.metallicCount a k`. -/
theorem odd_black_metallic_fork
    {x : Int → Bool} {lo p : Int}
    (hlo : x lo = true) (hzero : ∀ q, q < lo → x q = false) (hlop : lo ≤ p)
    (a m T0 : Nat)
    (hclock : ∀ t, evol x (T0 + t) p = Rule30OddBlackMetallicCapacity.oddBlackClock a m t)
    (M Q k : Nat) (hM : T0 ≤ M) (hQ : 0 < Q) :
    let P := a + 2 * m + 1
    let D := (p - lo).toNat
    ∃ i j, M ≤ i ∧ i < j ∧ P * Q ∣ j - i ∧
      j ≤ 2 * M + D + (P - 1) +
        2 * ((P * Q) * Rule30OddBlackMetallicCapacity.metallicCount a k) ∧
      (∀ s, evol x (i + s) p = evol x (j + s) p) ∧ ConfigPastFork x p (k * P) i j := by
  let P := a + 2 * m + 1
  have hP : 0 < P := by dsimp [P]; omega
  have hper : ∀ t, T0 ≤ t → evol x (t + P) p = evol x t p := by
    intro t ht
    rw [show t + P = T0 + ((t - T0) + P) by omega, hclock]
    have hmod : ((t - T0) + P) % P = (t - T0) % P := Nat.add_mod_right ..
    unfold Rule30OddBlackMetallicCapacity.oddBlackClock
    change decide (a ≤ ((t - T0) + P) % P) = _
    rw [hmod]
    have := hclock (t - T0)
    rw [show T0 + (t - T0) = t by omega] at this
    exact this.symm
  let D := (p - lo).toNat
  let B0 := 2 * M + D + 1
  let r := (T0 % P + P - B0 % P) % P
  have hr : r < P := Nat.mod_lt _ hP
  have hBmod : (B0 + r) % P = T0 % P := by
    have hb : B0 % P < P := Nat.mod_lt _ hP
    have ht : T0 % P < P := Nat.mod_lt _ hP
    dsimp only [r]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hbmod_le : B0 % P ≤ B0 := Nat.mod_le B0 P
    have heq : B0 + (T0 % P + P - B0 % P) = T0 % P + P + (B0 - B0 % P) := by omega
    rw [heq, show B0 - B0 % P = P * (B0 / P) by have := Nat.mod_add_div B0 P; omega]
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.add_mod_right,
      Nat.mod_eq_of_lt ht]
  let S := P * Q
  let cov := Rule30OddBlackMetallicCapacity.metallicCover a m false k
  let C := Rule30OddBlackMetallicCapacity.metallicCount a k
  have hcov_spec := Rule30OddBlackMetallicCapacity.odd_black_metallic_trace_cover_and_bound a m k
  have hcov_len : cov.length = C := hcov_spec.1
  let age := fun n : Nat => 2 * M + D + r + S * C + S * n + 1
  let trace := fun n : Nat =>
    (List.range (k * P)).map (fun s => evol x (age n + s) (p - 1))
  have hcol_clock (n s : Nat) : evol x (age n + s) p =
      Rule30OddBlackMetallicCapacity.oddBlackClock a m s := by
    have hage_mod : age n % P = T0 % P := by
      have hage_eq : age n = (B0 + r) + (Q * (C + n)) * P := by
        dsimp only [age, B0, S]
        have : P * Q * C + P * Q * n = Q * (C + n) * P := by
          rw [← Nat.mul_add, Nat.mul_assoc, Nat.mul_comm P (Q * (C + n))]
        omega
      rw [hage_eq, Nat.add_mul_mod_self_right, hBmod]
    have hshift : (age n - T0) % P = 0 := by
      have hge : T0 ≤ age n := by dsimp [age]; omega
      have h1 := Nat.mod_add_div (age n) P
      have h2 := Nat.mod_add_div T0 P
      have hsub : age n - T0 = P * (age n / P - T0 / P) := by
        have hdiv : T0 / P ≤ age n / P := Nat.div_le_div_right hge
        have hmul : P * (age n / P - T0 / P) = P * (age n / P) - P * (T0 / P) :=
          Nat.mul_sub_left_distrib ..
        omega
      rw [hsub, Nat.mul_mod_right]
    have heq : age n + s = T0 + ((age n - T0) + s) := by dsimp [age]; omega
    rw [heq, hclock]
    unfold Rule30OddBlackMetallicCapacity.oddBlackClock
    change decide (a ≤ ((age n - T0) + s) % P) = decide (a ≤ s % P)
    rw [Nat.add_mod, hshift, Nat.zero_add, Nat.mod_mod]
  have hmem : ∀ n, trace n ∈ cov := by
    intro n
    exact hcov_spec.2.1 (fun _ _ => rfl) (fun s _ => hcol_clock n s)
  obtain ⟨u, v, huv, hvlen, hsame_trace⟩ :=
    Rule30ZeroBoundaryBarriers.pigeonhole_gen cov trace hmem
  have hvC : v ≤ C := by omega
  have hsame_mask : ∀ s < k * P,
      Rule30FiniteMaskedJen.orCol x p (age u + s) =
        Rule30FiniteMaskedJen.orCol x p (age v + s) := by
    intro s hs
    have hget := congrArg (fun l : List Bool => l.getD s false) hsame_trace
    have htr : evol x (age u + s) (p - 1) = evol x (age v + s) (p - 1) := by
      simpa only [trace, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hs, Option.map_some, Option.getD_some] using hget
    rw [Rule30FiniteMaskedJen.evol_left' x (age u + s) p,
      Rule30FiniteMaskedJen.evol_left' x (age v + s) p,
      show age u + s + 1 = age u + (s + 1) by omega,
      show age v + s + 1 = age v + (s + 1) by omega,
      hcol_clock u (s + 1), hcol_clock v (s + 1)] at htr
    exact xor_cancel_left htr
  obtain ⟨i, j, hMi, hij, hdvd, hjb, hce, hfork⟩ :=
    fork_of_aligned_mask_collision hlo hzero hlop hP hper hM hQ
      (r := r) (C := C) ⟨u, v, huv, hvC, hsame_mask⟩
  have hr_le : r ≤ P - 1 := by omega
  have hjb' : j ≤ 2 * M + D + (P - 1) + 2 * (S * C) := by
    calc
      j ≤ 2 * M + D + r + 2 * (S * C) := hjb
      _ ≤ 2 * M + D + (P - 1) + 2 * (S * C) := by omega
  exact ⟨i, j, hMi, hij, hdvd, hjb', hce, hfork⟩

/-! ### Single-seed seven-cell horizon, diagonal phases, and reader criteria -/

/-- Under a proposed period `P` from `T`, the single-seed orbit exhibits a `Rule30PastSwap.PastFork`
of width `K` at phase spacing `P * Q` with later age bounded by
`2 * M + 2 * ((P * Q) * (24 * 63^K / 53^K))`. -/
theorem sevenCell_periodic_fork {T P : Nat} (hP : 0 < P)
    (hper : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0)
    (M K Q : Nat) (hM : T ≤ M) (hK : 1 ≤ K) (hQ : 0 < Q) :
    ∃ i j, M ≤ i ∧ i < j ∧ P * Q ∣ j - i ∧
      j ≤ 2 * M + 2 * ((P * Q) * (24 * 63 ^ K / 53 ^ K)) ∧
      (∀ s, cell (i + s) 0 = cell (j + s) 0) ∧ Rule30PastSwap.PastFork K i j := by
  have hper' : ∀ t, T ≤ t → evol seed (t + P) 0 = evol seed t 0 := by
    intro t ht; simpa only [evol_seed] using hper t ht
  obtain ⟨i, j, hMi, hij, hdvd, hjb, hce, hfork⟩ :=
    finite_channel_fork (x := seed) (lo := 0) (p := 0)
      (by decide) (fun q hq => by simp [seed]; omega) (by omega)
      (fun c => Rule30SevenCellChannel.words c 0) Rule30SevenCellChannel.candidate_cover
      hP hper' M K Q hM hQ
  have hC : (Rule30SevenCellChannel.words
      (Rule30Certificates.HorizontalDiversity.segment
        (fun t => evol seed t 0) (2 * M + ((0 : Int) - 0).toNat + 1) K) 0).length ≤
      24 * 63 ^ K / 53 ^ K := by
    have hmul := Rule30SevenCellChannel.masked_word_count
      (Rule30Certificates.HorizontalDiversity.segment
        (fun t => evol seed t 0) (2 * M + ((0 : Int) - 0).toNat + 1) K)
    have hlen : (Rule30Certificates.HorizontalDiversity.segment
        (fun t => evol seed t 0) (2 * M + ((0 : Int) - 0).toNat + 1) K).length = K := by
      have aux (f : Nat → Bool) (t n : Nat) :
          (Rule30Certificates.HorizontalDiversity.segment f t n).length = n := by
        induction n generalizing t with
        | zero => rfl
        | succ n ih => simp [Rule30Certificates.HorizontalDiversity.segment, ih]
      exact aux ..
    rw [hlen] at hmul
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 53))).mpr hmul
  have hjb' : j ≤ 2 * M + 2 * ((P * Q) * (24 * 63 ^ K / 53 ^ K)) := by
    have hmul := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (P * Q) hC)
    simpa only [show ((0 : Int) - 0).toNat = 0 by decide, Nat.add_zero] using
      Nat.le_trans hjb (Nat.add_le_add_left hmul (2 * M))
  refine ⟨i, j, hMi, hij, hdvd, hjb', ?_, (configPastFork_seed_iff_pastFork hK).mp hfork⟩
  intro s
  simpa only [evol_seed] using hce s

private theorem settled_left_diagonals (W : Nat) :
    ∃ N, ∀ k ≤ W, ∀ t, N ≤ t →
      Rule30Diagonals.D k (t + 2 ^ k) = Rule30Diagonals.D k t := by
  induction W with
  | zero =>
    obtain ⟨N, hN⟩ := Rule30Diagonals.D_periodic 0
    exact ⟨N, fun k hk t ht => by
      have : k = 0 := by omega
      subst k
      exact hN t ht⟩
  | succ W ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨N', hN'⟩ := Rule30Diagonals.D_periodic (W + 1)
    refine ⟨max N N', fun k hk t ht => ?_⟩
    by_cases hle : k ≤ W
    · exact hN k hle t (by omega)
    · have : k = W + 1 := by omega
      subst k
      exact hN' t (by omega)

/-- Under a proposed period `P` from `T`, seven-cell periodic forks can also be aligned to match
both left and right diagonals `Rule30Diagonals.D k` and `Rule30Diagonals.R k` for all `k ≤ W` and
every common future shift `s`. -/
theorem sevenCell_same_edges_fork {T P : Nat} (hP : 0 < P)
    (hper : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0)
    (M K Q W : Nat) (hK : 1 ≤ K) (hQ : 0 < Q) :
    ∃ i j, M ≤ i ∧ i < j ∧ P * Q ∣ j - i ∧
      (∀ s, cell (i + s) 0 = cell (j + s) 0) ∧ Rule30PastSwap.PastFork K i j ∧
      ∀ k ≤ W, ∀ s : Nat,
        Rule30Diagonals.D k (i + s) = Rule30Diagonals.D k (j + s) ∧
        Rule30Diagonals.R k (i + s) = Rule30Diagonals.R k (j + s) := by
  obtain ⟨N, hN⟩ := settled_left_diagonals W
  obtain ⟨i, j, hMi, hij, hdvd, _, hce, hfork⟩ :=
    sevenCell_periodic_fork hP hper (max T (max M N)) K (Q * 2 ^ W)
      (by omega) hK (Nat.mul_pos hQ (Nat.two_pow_pos W))
  have hPQ : P * Q ∣ j - i :=
    Nat.dvd_trans ⟨2 ^ W, by rw [Nat.mul_assoc]⟩ hdvd
  refine ⟨i, j, by omega, hij, hPQ, hce, hfork, fun k hk s => ?_⟩
  have h2W : 2 ^ W ∣ j - i :=
    Nat.dvd_trans ⟨P * Q, by rw [Nat.mul_comm (2 ^ W), Nat.mul_assoc]⟩ hdvd
  have h2k : 2 ^ k ∣ j - i := Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) h2W
  obtain ⟨q, hq⟩ := h2k
  have heq : j + s = (i + s) + q * 2 ^ k := by rw [Nat.mul_comm q]; omega
  constructor
  · rw [heq]
    exact (periodic_mul (hN k hk) q (i + s) (by omega)).symm
  · rw [heq]
    exact (periodic_mul (T := 0) (fun t _ => Rule30Diagonals.R_periodic k t)
      q (i + s) (Nat.zero_le _)).symm

/-- `Problem1` follows if, for fixed `(M, Q)` and every multiplier `A > 0`, some agreement width
`K > 0` admits a window reader up to age `A * 63^K / 53^K`. -/
theorem problem1_of_sevenCell_read_scales (M Q : Nat) (hQ : 0 < Q)
    (reader : ∀ A, 0 < A → ∃ K, 0 < K ∧ ReadsWindowAt M Q (A * 63 ^ K / 53 ^ K) K) :
    Rule30Prize.Problem1 := by
  rintro ⟨T, P, hP, hper⟩
  let B := max M (2 * T)
  let S := P * Q
  let A := 2 * B + 48 * S
  have hS : 0 < S := Nat.mul_pos hP hQ
  obtain ⟨K, hK, hread⟩ := reader A (by dsimp [A]; omega)
  obtain ⟨i, j, hBi, hij, hdvd, hjb, hce, hfork⟩ :=
    sevenCell_periodic_fork hP hper B K Q (by dsimp [B]; omega) (by omega) hQ
  have hcap : j ≤ A * 63 ^ K / 53 ^ K := by
    have hpow_pos : 0 < 53 ^ K := Nat.pow_pos (by decide : 0 < 53)
    apply (Nat.le_div_iff_mul_le hpow_pos).mpr
    have hB_term : 2 * B * 53 ^ K ≤ 2 * B * 63 ^ K :=
      Nat.mul_le_mul_left (2 * B) (Nat.pow_le_pow_left (by decide : 53 ≤ 63) K)
    have hS_term : 2 * (S * (24 * 63 ^ K / 53 ^ K)) * 53 ^ K ≤ 48 * S * 63 ^ K := by
      calc
        2 * (S * (24 * 63 ^ K / 53 ^ K)) * 53 ^ K
            = (2 * S) * ((24 * 63 ^ K / 53 ^ K) * 53 ^ K) := by
                simp only [Nat.mul_assoc]
        _ ≤ (2 * S) * (24 * 63 ^ K) :=
              Nat.mul_le_mul_left (2 * S) (Nat.div_mul_le_self _ _)
        _ = 48 * S * 63 ^ K := by
              rw [show (2 * S) * (24 * 63 ^ K) = (2 * 24 * S) * 63 ^ K by
                simp only [Nat.mul_comm, Nat.mul_assoc]]
    calc
      j * 53 ^ K
          ≤ (2 * B + 2 * (S * (24 * 63 ^ K / 53 ^ K))) * 53 ^ K :=
            Nat.mul_le_mul_right _ hjb
      _ = 2 * B * 53 ^ K + 2 * (S * (24 * 63 ^ K / 53 ^ K)) * 53 ^ K :=
            Nat.add_mul ..
      _ ≤ 2 * B * 63 ^ K + 48 * S * 63 ^ K := Nat.add_le_add hB_term hS_term
      _ = A * 63 ^ K := by dsimp [A]; rw [Nat.add_mul]
  have hshift : ∀ t, i / 2 ≤ t → t ≤ i + K + 1 → cell t 0 = cell (t + (j - i)) 0 := by
    intro t ht _
    obtain ⟨q, hq⟩ := hdvd
    have hPd : P ∣ j - i := ⟨Q * q, by rw [hq, Nat.mul_assoc]⟩
    obtain ⟨m, hm⟩ := hPd
    rw [hm, Nat.mul_comm P m]
    exact (periodic_mul hper m t (by dsimp [B] at hBi; omega)).symm
  have hQdiv : Q ∣ j - i := Nat.dvd_trans (Nat.dvd_mul_left Q P) hdvd
  exact hfork.2.2.1 (hread i j (by dsimp [B] at hBi; omega) hij hQdiv hcap
    hfork.1 hfork.2.1 hshift hfork.2.2.2.2.2.2)

/-- `ReadsWindowAt` specializes definitionally to `Rule30MaskedForkRate.ReadsAt`, and since
`63^4 ≤ 2 * 53^4`, `Problem1` follows from a reader growing like `2^m` at agreement width `4 * m`
(halving the exponent in `Rule30MaskedForkRate.problem1_of_read_scales`). -/
theorem problem1_of_quad_read_scales (M Q : Nat) (hQ : 0 < Q) :
    (∀ A n, ReadsWindowAt M Q (A * 2 ^ n) (2 * n) ↔ Rule30MaskedForkRate.ReadsAt M Q A n) ∧
    ((∀ A, 0 < A → ∃ m, 0 < m ∧ ReadsWindowAt M Q (A * 2 ^ m) (4 * m)) →
      Rule30Prize.Problem1) := by
  refine ⟨fun _ _ => Iff.rfl, fun reader => ?_⟩
  apply problem1_of_sevenCell_read_scales M Q hQ
  intro A hA
  obtain ⟨m, hm, hread⟩ := reader A hA
  refine ⟨4 * m, by omega, ?_⟩
  have hbase : 63 ^ 4 ≤ 2 * 53 ^ 4 := by decide
  have hpow : 63 ^ (4 * m) ≤ 2 ^ m * 53 ^ (4 * m) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hbase m
  have hle : A * 63 ^ (4 * m) / 53 ^ (4 * m) ≤ A * 2 ^ m := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (53 ^ (4 * m)), Nat.mul_assoc]
    exact Nat.mul_le_mul_left A hpow
  intro i j hi hij hd hjb hwi hwj hshift hagree
  exact hread i j hi hij hd (Nat.le_trans hjb hle) hwi hwj hshift hagree

/-! ### Converse linear-age lower bound and finite-seed origin barrier -/

/-- Left-edge linear lower bound on fork agreement width, paired with finite-seed witnesses from
`Rule30DelayedPastFork.finite_delayed_fork` exhibiting `ConfigPastFork y 0 K M (M + Q * (M + 11))`
for every `(M, Q, K)` with `0 < Q`. -/
theorem finite_left_fork_age_lower_bound_and_origin_barrier :
    (∀ (x : Int → Bool) (lo p : Int), x lo = true → (∀ q, q < lo → x q = false) → lo ≤ p →
      ∀ (i j K : Nat), i < j →
        Rule30LateObservation.Agree (evol x (i + 1)) (evol x (j + 1)) (p - (K : Int)) p →
        K ≤ j + (p - lo).toNat) ∧
    (∀ (M Q K : Nat), 0 < Q →
      let P := M + 11
      let j := M + Q * P
      let L := j + 1 + K
      ∃ y : Int → Bool,
        (∀ z, z < -(L : Int) ∨ (M : Int) + 2 < z → y z = false) ∧
        (∀ z, 1 ≤ z → y z = Rule30DelayedPastFork.source M z) ∧
        (∀ t, t ≤ L → evol y t 0 = Rule30DelayedPastFork.clock (M + 9) t) ∧
        Q ∣ j - M ∧ ConfigPastFork y 0 K M j) := by
  constructor
  · intro x lo p hlo hzero hlop i j K hij hagree
    apply Classical.byContradiction
    intro hgt
    let z : Int := lo - ((j + 1 : Nat) : Int)
    have hEq := hagree z (by dsimp [z]; omega) (by dsimp [z]; omega)
    have hB := Rule30FiniteConfigs.evol_left_edge hlo hzero (j + 1)
    have hW := Rule30FiniteConfigs.evol_eq_false_of_lt hzero (i + 1) z (by dsimp [z]; omega)
    exact Bool.noConfusion (hW.symm.trans (hEq.trans hB))
  · intro M Q K hQ
    let P := M + 11
    let j := M + Q * P
    let L := j + 1 + K
    obtain ⟨y, hsupp, hright, hclk, hM1, hj1, hsat, hrow⟩ :=
      Rule30DelayedPastFork.finite_delayed_fork M Q K hQ
    have hQP : Q * P = Q * (M + 11) := rfl
    have hclock_eq : ∀ q u, u < P → Rule30DelayedPastFork.clock (M + 9) (q * P + u) =
        decide (M + 9 ≤ u) := by
      intro q u hu
      simp only [Rule30DelayedPastFork.clock, P, Nat.add_mod,
        show M + 9 + 2 = M + 11 by omega, Nat.mul_mod_left, Nat.zero_add,
        Nat.mod_eq_of_lt hu]
    have hM0 : evol y M 0 = false := by
      rw [hclk M (by omega)]
      have := hclock_eq 0 M (by omega)
      simp only [Nat.zero_mul, Nat.zero_add] at this
      rw [this]
      simp only [decide_eq_false_iff_not]
      omega
    have hj0 : evol y j 0 = false := by
      rw [hclk j (by omega)]
      have := hclock_eq Q M (by omega)
      rw [show Q * P + M = j by omega] at this
      rw [this]
      simp only [decide_eq_false_iff_not]
      omega
    have hMnext : evol y (M + 1) 0 = evol y (j + 1) 0 := by
      rw [hclk (M + 1) (by omega), hclk (j + 1) (by omega)]
      have h1 := hclock_eq 0 (M + 1) (by omega)
      have h2 := hclock_eq Q (M + 1) (by omega)
      simp only [Nat.zero_mul, Nat.zero_add] at h1
      rw [show Q * P + (M + 1) = j + 1 by omega] at h2
      rw [h1, h2]
    have hd1 : evol y M (0 - 1) ≠ evol y j (0 - 1) := by
      rw [Rule30FiniteMaskedJen.evol_left' y M 0, Rule30FiniteMaskedJen.evol_left' y j 0, hMnext]
      unfold Rule30FiniteMaskedJen.orCol
      rw [show (0 : Int) + 1 = 1 by decide, hM0, hj0, hM1, hj1]
      intro heq
      cases evol y (j + 1) 0 <;> simp_all
    have hd2 : 1 ≤ K → evol y M (0 - 2) ≠ evol y j (0 - 2) := by
      intro hK
      have hmid : evol y (M + 1) (-1) = evol y (j + 1) (-1) :=
        hrow (-1) (by omega) (by decide)
      rw [show (0 : Int) - 2 = (-1) - 1 by decide,
        Rule30FiniteMaskedJen.evol_left' y M (-1),
        Rule30FiniteMaskedJen.evol_left' y j (-1), hmid]
      unfold Rule30FiniteMaskedJen.orCol
      rw [show (-1 : Int) + 1 = 0 by decide, hM0, hj0]
      change xor (evol y (j + 1) (-1)) (evol y M (0 - 1) || false) ≠
        xor (evol y (j + 1) (-1)) (evol y j (0 - 1) || false)
      intro heq
      apply hd1
      cases evol y (j + 1) (-1) <;>
        cases evol y M (0 - 1) <;>
        cases evol y j (0 - 1) <;> simp_all
    refine ⟨y, hsupp, hright, hclk, ⟨P, by omega⟩, ?_⟩
    refine ⟨hM0, hj0, ?_, hd1, hd2, ?_, ?_⟩
    · simpa only [show (0 : Int) + 1 = 1 by decide, hM1, hj1] using (by decide : false ≠ true)
    · intro s hs
      have := hsat s hs
      simpa only [Rule30DelayedPastFork.mask, Rule30FiniteMaskedJen.orCol,
        show (0 : Int) + 1 = 1 by decide] using this.1.trans this.2.symm
    · intro z hzl hzr
      exact hrow z (by simpa only [show (0 : Int) - (K : Int) = -(K : Int) by omega] using hzl) hzr

end Ruliology.CellularAutomata.Rule30PeriodicClockFork
