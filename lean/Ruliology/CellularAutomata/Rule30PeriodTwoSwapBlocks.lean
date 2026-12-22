module

public import Ruliology.CellularAutomata.Rule30PeriodTwoGapFamilies
public import Ruliology.CellularAutomata.Rule30GE2Returns

/-!
# Swap blocks: a continuum of period-2 traces inside the family language

Let `block x` be the eleven gaps `(5, 3)` or `(3, 5)` (as `x` is `true` or `false`), followed by
`3, 5, 5, 5, 5, 3, 5, 5, 5`. Both blocks have 49 gaps, so 98 ticks, and a gap `g` is written as one
white tick and `2 g - 1` black ticks (`rawGap`). For each choice sequence `c : Nat → Bool`, `tape c`
is the left trace made of the blocks `block (c 0), block (c 1), …`. Changing one choice (a *swap*)
changes the trace only at the offsets `6` and `10` of that block.

**The family language holds on every swap trace.** `tape_GE2FamilyWords`: for every `c` and every
horizon `m`, `GE2FamilyWords (tape c) m` holds (`Rule30PeriodTwoGapFamilies`). That is the period-2
shape, the `E2` automaton (its state is `50` at every block boundary), the thirty excluded gap words of
`Rule30PeriodTwoGE6Exclusions` and every word of the two gap-word families. The proof is one
two-block check (`pair_checks`): every excluded word has at most 27 bits and every family word ends with
one of six short end words, so a reading would fall inside two consecutive blocks.

**The seed bits at `98 n + 6` are free.** A left trace of length `N` has one residue `canonical w N`
below `2 ^ N` (`existsWord`, `uniqueWord`). `triangular`: if two choice sequences agree before block
`n`, the bits of their residues at `probe n = 98 n + 6` agree exactly when the choices at `n` agree.
So every assignment of those bits comes from a swap trace (`arbitrary_initial_probes`), and the trace
whose probes are all black lies in the family language at every horizon but comes from no finite seed
(`family_trace_without_seed`). For a finite seed the whole schedule is the greedy schedule of its probe
bits (`forced_schedule`), so seeds of width at most `W` are fixed by the first `(W + 91) / 98` choices
(`seeds_eq_of_prefix`); a nonzero seed breaks any lag of blocks (`macro_lag_breaks`).

**The first swap can be erased.** The sideways inverse (`columns`, `pack`, `initial`) reconstructs every
seed bit from the trace. `eventually_same_reconstruction`: changing only the first choice changes no
reconstructed bit from depth `70` on, whatever the later blocks; so it does not decide whether a finite
seed exists (`finite_invariant_first_swap`). Two explicit finite seeds `seedA`, `seedB` give the two
versions of the first block; their traces differ at the ticks `6` and `10`, and their rows are equal from
the tick `11` on (`finite_swap_witness`, `finite_swap_merges_forever`). This is the trace-side analogue of
the erasure of isolated black driver ticks, `erase_preserves`, in `Rule30PeriodicRestartFailure`.

Nothing here decides `NoSeedGE2FamilyWords`. `trace` and the seed congruences are those of
`Rule30GE2Returns`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30PeriodTwoSwapBlocks

open Rule30ZeroBoundary.IntegerForm (F iter)
open Rule30GE2Returns (trace Word bitF iterAgree edgeEq modEq_iff_traceEq word_iff_mod iterAdd)
open Rule30GateTrapWords (gapWord Reads)
open Rule30PeriodTwoExclusions (kickOfLeft AvoidsWordBefore)
open Rule30PeriodTwoWidth13 (tr GE2 run run_succ run_congr)
open Rule30PeriodTwoGE6Exclusions (GE2ThirtyWords thirtyExcludedGapWords)
open Rule30PeriodTwoGapFamilies (FamilyGapWord GE2FamilyWords GateLoop reads_append_right)

/-! ### Residues of finite traces -/

/-- The kit trace `tr` is the boundary trace `trace` of `Rule30GE2Returns`. -/
theorem tr_eq_trace (X t : Nat) : tr X t = trace X t := rfl

/-- The highest black bit is exactly at index `w`. -/
def Top (X w : Nat) : Prop :=
  X.testBit w = true ∧ ∀ i > w, X.testBit i = false

/-- The outer edge advances exactly one site per step. -/
theorem topStep {X w : Nat} (h : Top X w) : Top (F X) (w + 1) := by
  constructor
  · rw [bitF, h.2 _ (by omega), h.2 _ (by omega), show w + 1 - 1 = w by omega, h.1]
    simp
  · intro i hi
    rw [bitF, h.2 _ (by omega), h.2 _ (by omega), h.2 _ (by omega)]
    simp

theorem topIter {X w : Nat} (h : Top X w) (t : Nat) : Top (iter F t X) (w + t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact topStep ih

/-- A finite nonzero seed of top bit `w` breaks any proposed lag `p` from time `T` within
`w + T + p + 1` samples. -/
theorem lagWitness {X w : Nat} (h : Top X w) (T p : Nat) (hp : 0 < p) :
    ∃ j < w + T + p + 1, trace X (T + j + p) ≠ trace X (T + j) := by
  classical
  apply Classical.byContradiction
  intro hn
  let U := iter F T X
  let V := iter F (T + p) X
  have ht : ∀ j < w + T + p + 1, trace U j = trace V j := by
    intro j hj
    unfold trace U V
    rw [← iterAdd, ← iterAdd, show T + p + j = T + j + p by omega]
    apply Classical.byContradiction
    intro hne
    exact hn ⟨j, hj, Ne.symm hne⟩
  have em := (modEq_iff_traceEq U V (w + T + p + 1)).mpr ht
  have e := congrArg (fun z : Nat => z.testBit (w + T + p)) em
  have hb : U.testBit (w + T + p) = V.testBit (w + T + p) := by
    simpa [Nat.testBit_mod_two_pow] using e
  have hu := (topIter h T).2 (w + T + p) (by omega)
  have hv := (topIter h (T + p)).1
  change V.testBit (w + (T + p)) = true at hv
  rw [show w + (T + p) = w + T + p by omega] at hv
  change U.testBit (w + T + p) = false at hu
  rw [hu, hv] at hb
  contradiction

/-- Every length-`N` trace has a residue below `2 ^ N`; the next trace bit is set by one new seed
bit. -/
theorem existsWord (w : Nat → Bool) : ∀ N, ∃ X < 2 ^ N, Word N X w
  | 0 => ⟨0, by decide, fun t ht => by omega⟩
  | n + 1 => by
    obtain ⟨X, hX, hword⟩ := existsWord w n
    by_cases h : trace X n = w n
    · refine ⟨X, by rw [Nat.pow_succ]; omega, fun t ht => ?_⟩
      by_cases hl : t < n
      · exact hword t hl
      · rw [show t = n by omega]; exact h
    · let Y := 2 ^ n + X
      have hy : Y < 2 ^ (n + 1) := by unfold Y; rw [Nat.pow_succ]; omega
      have bits : ∀ i < n, X.testBit i = Y.testBit i := by
        intro i hi
        unfold Y
        rw [Nat.testBit_two_pow_add_gt hi]
      have different : X.testBit n ≠ Y.testBit n := by
        unfold Y
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hX]
        decide
      have traceDifferent : trace X n ≠ trace Y n := by
        intro he
        have edge := edgeEq (X := X) (Y := Y) n 0 (by simpa using bits)
        exact different (by simpa using edge.mp he)
      have last : trace Y n = w n := by
        cases hx : trace X n <;> cases hy' : trace Y n <;> cases hw : w n <;> simp_all
      refine ⟨Y, hy, fun t ht => ?_⟩
      by_cases hl : t < n
      · exact (iterAgree t n bits 0 (by omega)).symm.trans (hword t hl)
      · rw [show t = n by omega]; exact last

/-- Equal traces of length `N` give equal residues below `2 ^ N`. -/
theorem uniqueWord {N X Y : Nat} {w : Nat → Bool}
    (hx : X < 2 ^ N) (hy : Y < 2 ^ N) (wx : Word N X w) (wy : Word N Y w) : X = Y := by
  have he := (modEq_iff_traceEq X Y N).mpr (fun t ht => (wx t ht).trans (wy t ht).symm)
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at he

/-- The residue of length `N` of the trace `w`. -/
noncomputable def canonical (w : Nat → Bool) (N : Nat) : Nat :=
  Classical.choose (existsWord w N)

theorem canonical_spec (w : Nat → Bool) (N : Nat) :
    canonical w N < 2 ^ N ∧ Word N (canonical w N) w :=
  Classical.choose_spec (existsWord w N)

theorem canonical_compatible (w : Nat → Bool) {M N : Nat} (h : M ≤ N) :
    canonical w N % 2 ^ M = canonical w M := by
  apply (word_iff_mod M _ _ w (canonical_spec w M).2 (canonical_spec w M).1).mp
  intro t ht
  exact (canonical_spec w N).2 t (by omega)

/-- A finite seed realizes `w` exactly when its residues stop growing. -/
theorem finiteSeed_iff_stabilizes (w : Nat → Bool) :
    (∃ X, ∀ t, trace X t = w t) ↔ ∃ N, ∀ n ≥ N, canonical w n = canonical w N := by
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X + 1, fun n hn => ?_⟩
    have e (j : Nat) (hj : X + 1 ≤ j) : canonical w j = X := by
      apply uniqueWord (canonical_spec w j).1 _ (canonical_spec w j).2 (fun t _ => hX t)
      exact Nat.lt_trans (by omega : X < j) Nat.lt_two_pow_self
    rw [e n hn, e (X + 1) (by omega)]
  · rintro ⟨N, hs⟩
    refine ⟨canonical w N, fun t => ?_⟩
    have e := (canonical_spec w (N + t + 1)).2 t (by omega)
    rw [hs (N + t + 1) (by omega)] at e
    exact e

/-! ### Swap blocks -/

/-- The eleven gaps of a block: `(5, 3)` or `(3, 5)`, then `3, 5, 5, 5, 5, 3, 5, 5, 5`. -/
def block (b : Bool) : List Nat :=
  (if b then [5, 3] else [3, 5]) ++ [3, 5, 5, 5, 5, 3, 5, 5, 5]

theorem block_sum (b : Bool) : (block b).sum = 49 := by cases b <;> decide

/-- A gap `g`: one white tick, then `2 g - 1` black ticks. -/
def rawGap (g : Nat) : List Bool := false :: List.replicate (2 * g - 1) true

/-- The 98 ticks of a block. -/
def rawBlock (c : Bool) : List Bool := (block c).flatMap rawGap

theorem rawBlock_length (c : Bool) : (rawBlock c).length = 98 := by cases c <;> decide

/-- The left trace of the choice sequence `c`. -/
def tape (c : Nat → Bool) (t : Nat) : Bool :=
  ((rawBlock (c (t / 98)))[t % 98]?).getD false

/-- Two consecutive blocks. -/
def pairTape (x y : Bool) (i : Nat) : Bool :=
  ((rawBlock x ++ rawBlock y)[i]?).getD false

theorem tape_pair (c : Nat → Bool) (q i : Nat) (hi : i < 196) :
    tape c (98 * q + i) = pairTape (c q) (c (q + 1)) i := by
  unfold tape pairTape
  by_cases h : i < 98
  · rw [show (98 * q + i) / 98 = q by omega, show (98 * q + i) % 98 = i by omega,
      List.getElem?_append_left (by rw [rawBlock_length]; exact h)]
  · rw [show (98 * q + i) / 98 = q + 1 by omega, show (98 * q + i) % 98 = i - 98 by omega,
      List.getElem?_append_right (by rw [rawBlock_length]; omega), rawBlock_length]

/-- The kick sequence of a swap trace, read on two blocks. -/
theorem kick_pair (c : Nat → Bool) (q i : Nat) (hi : i < 98) :
    kickOfLeft (tape c) (49 * q + i) = !pairTape (c q) (c (q + 1)) (2 * i) := by
  unfold kickOfLeft
  rw [show 2 * (49 * q + i) = 98 * q + 2 * i by omega, tape_pair c q (2 * i) (by omega)]

/-- The six end words of the two gap-word families. -/
def familyEnds : List (List Nat) :=
  [[3, 5, 5, 2], [3, 3, 5, 3], [2], [5, 5, 2], [3, 5, 5, 3], [3, 5, 3, 3]]

/-- The words that no swap trace reads: the thirty excluded words and the six family ends. -/
def swapAvoided : List (List Bool) := thirtyExcludedGapWords ++ familyEnds.map gapWord

/-- The automaton input of the `E2` run on two blocks. -/
def pairKick (x y : Bool) (i : Nat) : Bool := i % 2 == 0 && !pairTape x y i

/-- **Two-block check.** Odd ticks black, no two consecutive even whites, a white first tick, no
reading of an avoided word that starts in the first block, and the `E2` run through one block from the
states `10` and `50`, ending at `50`. -/
theorem pair_checks : ∀ x y : Bool,
    pairTape x y 0 = false ∧
    (List.range 98).all (fun r => r % 2 == 0 || pairTape x y r) = true ∧
    (List.range 49).all (fun r => pairTape x y (2 * r) || pairTape x y (2 * r + 2)) = true ∧
    swapAvoided.all (fun w => decide (w.length ≤ 50) &&
      (List.range 49).all (fun r => (List.range w.length).any (fun i =>
        (!pairTape x y (2 * (r + i))) != w.getD i false))) = true ∧
    (List.range 99).all (fun i => (run 1 (pairKick x y) 10 i).isSome) = true ∧
    run 1 (pairKick x y) 10 98 = some 50 ∧
    (List.range 99).all (fun i => (run 1 (pairKick x y) 50 i).isSome) = true ∧
    run 1 (pairKick x y) 50 98 = some 50 := by
  decide +kernel

/-- The `E2` run continued from time `a`. -/
theorem run_add (mm : Nat) (k : Nat → Bool) (q0 a : Nat) : ∀ j,
    run mm k q0 (a + j) = (run mm k q0 a).bind (fun q => run mm (fun i => k (a + i)) q j)
  | 0 => by cases run mm k q0 a <;> rfl
  | j + 1 => by
    rw [show a + (j + 1) = (a + j) + 1 by omega, run_succ, run_add mm k q0 a j]
    cases run mm k q0 a with
    | none => rfl
    | some q => simp only [Option.bind_some, run_succ, Nat.add_assoc]

theorem kick_shift (c : Nat → Bool) (n i : Nat) (hi : i ≤ 98) :
    (fun s => s % 2 == 0 && !tape c s) (98 * n + i) = pairKick (c n) (c (n + 1)) i := by
  simp only [pairKick]
  rw [tape_pair c n i (by omega), show (98 * n + i) % 2 = i % 2 by omega]

theorem run_boundary (c : Nat → Bool) : ∀ n,
    run 1 (fun s => s % 2 == 0 && !tape c s) 10 (98 * n) = some (if n = 0 then 10 else 50)
  | 0 => rfl
  | n + 1 => by
    rw [show 98 * (n + 1) = 98 * n + 98 by omega, run_add, run_boundary c n]
    simp only [Option.bind_some]
    rw [run_congr 1 _ (pairKick (c n) (c (n + 1))) _ 98 (fun i hi => kick_shift c n i hi)]
    obtain ⟨-, -, -, -, -, h10, -, h50⟩ := pair_checks (c n) (c (n + 1))
    by_cases h : n = 0
    · subst h; simpa using h10
    · simp [h, h50]

theorem tape_E2Run (c : Nat → Bool) (j : Nat) :
    (run 1 (fun s => s % 2 == 0 && !tape c s) 10 j).isSome = true := by
  rw [show j = 98 * (j / 98) + j % 98 by omega, run_add, run_boundary]
  simp only [Option.bind_some]
  rw [run_congr 1 _ (pairKick (c (j / 98)) (c (j / 98 + 1))) _ (j % 98)
    (fun i hi => kick_shift c (j / 98) i (by omega))]
  obtain ⟨-, -, -, -, h10, -, h50, -⟩ := pair_checks (c (j / 98)) (c (j / 98 + 1))
  split
  · exact List.all_eq_true.mp h10 _ (List.mem_range.mpr (by omega))
  · exact List.all_eq_true.mp h50 _ (List.mem_range.mpr (by omega))

theorem tape_avoids (c : Nat → Bool) (j : Nat) {w : List Bool} (hw : w ∈ swapAvoided) :
    ¬ Reads (kickOfLeft (tape c)) j w := by
  intro hr
  obtain ⟨-, -, -, hav, -⟩ := pair_checks (c (j / 49)) (c (j / 49 + 1))
  have h := List.all_eq_true.mp hav w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨i, hi, hne⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hall (j % 49) (List.mem_range.mpr (by omega)))
  have hil := List.mem_range.mp hi
  have hk := hr i hil
  rw [show j + i = 49 * (j / 49) + (j % 49 + i) by omega, kick_pair c _ _ (by omega)] at hk
  rw [hk] at hne
  simp at hne

/-- `gapWord (p ++ d)` ends with `gapWord d`. -/
theorem gapWord_append : ∀ p d : List Nat,
    gapWord (p ++ d) = (gapWord p).dropLast ++ gapWord d
  | [], d => rfl
  | g :: p, d => by
    have hne : gapWord p ≠ [] := by
      rw [Rule30PeriodTwoGapFamilies.gapWord_eq_blocks]; simp
    simp only [List.cons_append, gapWord, gapWord_append p d]
    rw [List.dropLast_cons_of_ne_nil (by simp [hne]), List.dropLast_append_of_ne_nil hne]
    simp

theorem not_reads_family_tape (c : Nat → Bool) (j : Nat) {w : List Bool}
    (hw : FamilyGapWord w) : ¬ Reads (kickOfLeft (tape c)) j w := by
  have key : ∀ p d, d ∈ familyEnds → ¬ Reads (kickOfLeft (tape c)) j (gapWord (p ++ d)) := by
    intro p d hd hr
    rw [gapWord_append] at hr
    exact tape_avoids c _ (List.mem_append_right _ (List.mem_map_of_mem hd))
      (reads_append_right hr)
  rcases hw with ⟨xs, d, -, hd, rfl⟩ | ⟨k, d, hd, rfl⟩
  · exact key _ d (by rcases hd with rfl | rfl <;> decide)
  · exact key _ d (by rcases hd with rfl | rfl | rfl | rfl <;> decide)

/-- **Every swap trace lies in the family language at every horizon.** -/
theorem tape_GE2FamilyWords (c : Nat → Bool) (m : Nat) : GE2FamilyWords (tape c) m := by
  refine ⟨⟨⟨⟨fun _ => ?_, fun j _ => ?_, fun j _ => ?_⟩, fun j _ => tape_E2Run c j⟩,
    fun w hw j _ => tape_avoids c j (List.mem_append_left _ hw)⟩,
    fun w hw j _ => not_reads_family_tape c j hw⟩
  · have := (pair_checks (c 0) (c 1)).1
    rw [← tape_pair c 0 0 (by decide)] at this
    simpa using this
  · obtain ⟨-, hodd, -⟩ := pair_checks (c ((2 * j + 1) / 98)) (c ((2 * j + 1) / 98 + 1))
    have h := List.all_eq_true.mp hodd ((2 * j + 1) % 98) (List.mem_range.mpr (by omega))
    rw [← tape_pair c _ _ (by omega), show 98 * ((2 * j + 1) / 98) + (2 * j + 1) % 98 = 2 * j + 1
      by omega] at h
    have h2 : ((2 * j + 1) % 98 % 2 == 0) = false := by simp
    simpa [h2] using h
  · obtain ⟨-, -, hpair, -⟩ := pair_checks (c (j / 49)) (c (j / 49 + 1))
    have h := List.all_eq_true.mp hpair (j % 49) (List.mem_range.mpr (by omega))
    rw [← tape_pair c _ _ (by omega), ← tape_pair c _ _ (by omega),
      show 98 * (j / 49) + 2 * (j % 49) = 2 * j by omega,
      show 98 * (j / 49) + (2 * (j % 49) + 2) = 2 * j + 2 by omega] at h
    exact h

/-! ### The seed bits at `98 n + 6` -/

/-- The tick of block `n` where the two choices first differ. -/
def probe (n : Nat) : Nat := 98 * n + 6

/-- The seed bit at `probe n` of the residue of the trace up to `probe n`. -/
noncomputable def bit (c : Nat → Bool) (n : Nat) : Bool :=
  (canonical (tape c) (probe n + 1)).testBit (probe n)

theorem agree_trace_before {a b : Nat → Bool} {n : Nat}
    (h : ∀ i < n, a i = b i) : ∀ t < probe n, tape a t = tape b t := by
  intro t ht
  have H : t / 98 < n ∨ (t / 98 = n ∧ t % 98 < 6) := by unfold probe at ht; omega
  unfold tape
  rcases H with hlt | ⟨eq, r⟩
  · rw [h _ hlt]
  · have C : ∀ x y : Bool, ∀ q : Fin 6,
        ((rawBlock x)[q.val]?).getD false = ((rawBlock y)[q.val]?).getD false := by
      decide +kernel
    exact C _ _ ⟨_, r⟩

theorem tape_probe (a : Nat → Bool) (n : Nat) : tape a (probe n) = a n := by
  unfold probe tape
  rw [show (98 * n + 6) / 98 = n by omega, show (98 * n + 6) % 98 = 6 by omega]
  cases a n <;> decide +kernel

/-- Distinct choice sequences give distinct traces. -/
theorem tape_injective : Function.Injective tape := by
  intro a b h
  funext n
  rw [← tape_probe a n, ← tape_probe b n, h]

/-- **Triangularity.** If `a` and `b` agree before block `n`, their probe bits at `n` agree exactly
when their choices at `n` agree, however either sequence continues. -/
theorem triangular {a b : Nat → Bool} (n : Nat) (h : ∀ i < n, a i = b i) :
    bit a n = bit b n ↔ a n = b n := by
  let N := probe n
  let X := canonical (tape a) (N + 1)
  let Y := canonical (tape b) (N + 1)
  have ex (t : Nat) (ht : t < N + 1) : trace X t = tape a t := (canonical_spec _ _).2 t ht
  have ey (t : Nat) (ht : t < N + 1) : trace Y t = tape b t := (canonical_spec _ _).2 t ht
  have pref : X % 2 ^ N = Y % 2 ^ N := (modEq_iff_traceEq X Y N).mpr fun t ht =>
    (ex t (by omega)).trans ((agree_trace_before h t ht).trans (ey t (by omega)).symm)
  have bits : ∀ j < 0 + N, X.testBit j = Y.testBit j := by
    intro j hj
    have H := congrArg (fun z : Nat => z.testBit j) pref
    simpa [Nat.testBit_mod_two_pow, show j < N by omega] using H
  have eq := edgeEq (X := X) (Y := Y) N 0 bits
  rw [Nat.zero_add] at eq
  change (trace X N = trace Y N ↔ X.testBit N = Y.testBit N) at eq
  rw [ex N (by omega), ey N (by omega), tape_probe, tape_probe] at eq
  exact eq.symm

/-- `a` with its choice at `n` set to `v`. -/
def replace (a : Nat → Bool) (n : Nat) (v : Bool) : Nat → Bool :=
  fun i => if i = n then v else a i

/-- The greedy schedule: choose block `n` so that the probe bit `n` is `target n`. -/
noncomputable def stages (target : Nat → Bool) : Nat → Nat → Bool
  | 0 => fun _ => false
  | n + 1 =>
      let a := stages target n
      let x := replace a n false
      let y := replace a n true
      if bit x n = target n then x else y

theorem stages_keep (target : Nat → Bool) (n i : Nat) (h : i < n) :
    stages target (n + 1) i = stages target n i := by
  simp only [stages]
  split <;> simp [replace, show i ≠ n by omega]

theorem stages_stable (target : Nat → Bool) (n m i : Nat) (hn : n ≤ m) (hi : i < n) :
    stages target m i = stages target n i := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : n = m + 1
    · subst n; rfl
    · rw [stages_keep target m i (by omega), ih (by omega)]

theorem stage_attains (target : Nat → Bool) (n : Nat) :
    bit (stages target (n + 1)) n = target n := by
  let a := stages target n
  let x := replace a n false
  let y := replace a n true
  have e : bit x n ≠ bit y n := by
    intro e
    have h := (triangular n (a := x) (b := y)
      (fun i hi => by simp [x, y, replace, show i ≠ n by omega])).mp e
    simp [x, y, replace] at h
  change bit (if bit x n = target n then x else y) n = target n
  by_cases h : bit x n = target n
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    generalize bit x n = a' at e h
    generalize bit y n = b' at e ⊢
    generalize target n = d at h ⊢
    cases a' <;> cases b' <;> cases d <;> simp_all

/-- The limit of the greedy schedule. -/
noncomputable def choices (target : Nat → Bool) : Nat → Bool :=
  fun n => stages target (n + 1) n

/-- **Every assignment of the probe bits comes from a swap trace.** -/
theorem arbitrary_initial_probes (target : Nat → Bool) (n : Nat) :
    bit (choices target) n = target n := by
  have h (i : Nat) (hi : i < n) : choices target i = stages target (n + 1) i :=
    (stages_stable target (i + 1) (n + 1) i (by omega) (by omega)).symm
  have e := (triangular n h).mpr (show choices target n = stages target (n + 1) n by rfl)
  exact e.trans (stage_attains target n)

/-- The probe bits are free inside the family language. -/
theorem prescribed_in_GE2FamilyWords (target : Nat → Bool) :
    ∃ c : Nat → Bool, (∀ n, bit c n = target n) ∧ ∀ m, GE2FamilyWords (tape c) m :=
  ⟨choices target, arbitrary_initial_probes target, tape_GE2FamilyWords _⟩

theorem probe_matches_of_finite {c : Nat → Bool} {X n : Nat}
    (hX : ∀ t, trace X t = tape c t) (h : X < 2 ^ (probe n)) : bit c n = false := by
  let N := probe n
  have HX : X < 2 ^ (N + 1) :=
    Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_succ N))
  have e : canonical (tape c) (N + 1) = X :=
    uniqueWord (N := N + 1) (w := tape c) (canonical_spec (tape c) (N + 1)).1 HX
      (canonical_spec (tape c) (N + 1)).2 (fun t _ => hX t)
  exact (congrArg (fun z : Nat => z.testBit N) e).trans (Nat.testBit_lt_two_pow h)

/-- **A family trace without a finite seed.** The swap trace whose probe bits are all black lies in
`GE2FamilyWords` at every horizon, and no finite seed has it as its trace. -/
theorem family_trace_without_seed :
    ∃ c : Nat → Bool, (∀ m, GE2FamilyWords (tape c) m) ∧ ¬ ∃ X, ∀ t, tr X t = tape c t := by
  obtain ⟨c, hc, legal⟩ := prescribed_in_GE2FamilyWords (fun _ => true)
  refine ⟨c, legal, ?_⟩
  rintro ⟨X, hX⟩
  have H : X < 2 ^ (probe (X + 1)) :=
    Nat.lt_trans (show X < probe (X + 1) by unfold probe; omega) Nat.lt_two_pow_self
  exact Bool.noConfusion ((hc (X + 1)).symm.trans (probe_matches_of_finite hX H))

/-! ### Schedules of finite seeds -/

/-- The choices are determined by the probe bits. -/
theorem eq_of_probes {a b : Nat → Bool} (h : ∀ n, bit a n = bit b n) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih => exact (triangular n ih).mp (h n)

theorem bit_eq_seed {a : Nat → Bool} {X : Nat} (h : ∀ t, trace X t = tape a t) (n : Nat) :
    bit a n = X.testBit (probe n) := by
  have H := (modEq_iff_traceEq (canonical (tape a) (probe n + 1)) X (probe n + 1)).mpr
    (fun t ht => ((canonical_spec _ _).2 t ht).trans (h t).symm)
  have e := congrArg (fun z : Nat => z.testBit (probe n)) H
  simpa [bit, Nat.testBit_mod_two_pow] using e

/-- **Forced schedule.** A finite seed with a swap trace has the greedy schedule of its own probe
bits. -/
theorem forced_schedule {a : Nat → Bool} {X : Nat} (h : ∀ t, trace X t = tape a t) :
    a = choices (fun n => X.testBit (probe n)) := by
  apply eq_of_probes
  intro n
  rw [arbitrary_initial_probes, bit_eq_seed h]

theorem schedules_eq_of_prefix {a b : Nat → Bool} {X Y W : Nat}
    (hx : X < 2 ^ W) (hy : Y < 2 ^ W)
    (ha : ∀ t, trace X t = tape a t) (hb : ∀ t, trace Y t = tape b t)
    (pref : ∀ j, probe j < W → a j = b j) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases H : probe n < W
    · exact pref n H
    · apply (triangular n ih).mp
      exact (probe_matches_of_finite ha
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))).trans
        (probe_matches_of_finite hb
          (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem probe_before_width_iff (j W : Nat) : probe j < W ↔ j < (W + 91) / 98 := by
  unfold probe; omega

/-- Seeds below `2 ^ W` with swap traces are fixed by their first `(W + 91) / 98` choices. -/
theorem seeds_eq_of_prefix {a b : Nat → Bool} {X Y W : Nat}
    (hx : X < 2 ^ W) (hy : Y < 2 ^ W)
    (ha : ∀ t, trace X t = tape a t) (hb : ∀ t, trace Y t = tape b t)
    (pref : ∀ j < (W + 91) / 98, a j = b j) : X = Y := by
  have e := schedules_eq_of_prefix hx hy ha hb
    (fun j hj => pref j ((probe_before_width_iff j W).mp hj))
  exact uniqueWord hx hy (fun t _ => ha t)
    (fun t _ => (hb t).trans (congrArg (fun c => tape c t) e).symm)

/-- A nonzero finite seed with a swap trace breaks every lag `p` of blocks within a bounded delay. -/
theorem macro_lag_breaks {a : Nat → Bool} {X W : Nat}
    (hX : Top X W) (ha : ∀ t, trace X t = tape a t) (s p : Nat) (hp : 0 < p) :
    ∃ k ≤ (W + 98 * (s + p)) / 98, a (s + k) ≠ a (s + k + p) := by
  obtain ⟨j, hj, hne⟩ := lagWitness hX (98 * s) (98 * p) (by omega)
  refine ⟨j / 98, ?_, ?_⟩
  · omega
  · intro eq
    apply hne
    rw [ha, ha]
    unfold tape
    have d1 : (98 * s + j) / 98 = s + j / 98 := by omega
    have d2 : (98 * s + j + 98 * p) / 98 = s + j / 98 + p := by omega
    have m : (98 * s + j + 98 * p) % 98 = (98 * s + j) % 98 := by omega
    rw [d1, d2, m, eq]

/-! ### The sideways inverse -/

/-- Columns of the light cone, time in increasing bit positions, computed from the trace bits
`mask`. -/
def columns (mask : Nat) : Nat → Nat × Nat
  | 0 => (0, mask)
  | j + 1 =>
      let p := columns mask j
      (p.2, (p.2 >>> 1) ^^^ (p.2 ||| p.1))

theorem inverseBit (X t j : Nat) :
    (iter F t X).testBit (j + 1) =
      ((iter F (t + 1) X).testBit j ^^
        ((iter F t X).testBit j || (decide (1 ≤ j) && (iter F t X).testBit (j - 1)))) := by
  change _ = ((F (iter F t X)).testBit j ^^ _)
  rw [bitF]
  generalize (iter F t X).testBit (j + 1) = a
  generalize ((iter F t X).testBit j || (decide (1 ≤ j) && (iter F t X).testBit (j - 1))) = b
  cases a <;> cases b <;> rfl

theorem packed_correct {X mask N : Nat} (h : ∀ t < N, mask.testBit t = trace X t) :
    ∀ j t, j + t < N →
      ((columns mask j).2.testBit t = (iter F t X).testBit j) ∧
      ((columns mask j).1.testBit t = (decide (1 ≤ j) && (iter F t X).testBit (j - 1))) := by
  intro j
  induction j with
  | zero =>
    intro t ht
    exact ⟨h t (by omega), by simp [columns]⟩
  | succ j ih =>
    intro t ht
    have H := ih t (by omega)
    have H' := ih (t + 1) (by omega)
    constructor
    · change (((columns mask j).2 >>> 1) ^^^
        ((columns mask j).2 ||| (columns mask j).1)).testBit t = _
      rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
      rw [show 1 + t = t + 1 by omega, H.1, H.2, H'.1]
      exact (inverseBit X t j).symm
    · change (columns mask j).2.testBit t = _
      simpa using H.1

theorem packed_initial_bit {X mask N : Nat} (h : ∀ t < N, mask.testBit t = trace X t)
    {j : Nat} (hj : j < N) : (columns mask j).2.testBit 0 = X.testBit j :=
  (packed_correct h j 0 (by omega)).1

/-- The first `n` trace bits as an integer. -/
def pack (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => (if w 0 then 1 else 0) + 2 * pack (fun t => w (t + 1)) n

theorem pack_bit (n : Nat) : ∀ (w : Nat → Bool) (t : Nat), t < n → (pack w n).testBit t = w t := by
  induction n with
  | zero => intro w t h; omega
  | succ n ih =>
    intro w t h
    cases t with
    | zero => cases hw : w 0 <;> simp [pack, hw, Nat.testBit_zero]
    | succ t =>
      change ((if w 0 then 1 else 0) + 2 * pack (fun t => w (t + 1)) n).testBit (t + 1) = _
      rw [Nat.testBit_succ]
      have hdiv : ((if w 0 then 1 else 0) + 2 * pack (fun t => w (t + 1)) n) / 2 =
          pack (fun t => w (t + 1)) n := by
        cases w 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      rw [hdiv]
      exact ih _ t (by omega)

theorem pack_lt (N : Nat) (w : Nat → Bool) : pack w N < 2 ^ N := by
  induction N generalizing w with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack, Nat.pow_succ]
    have bound := ih (fun t => w (t + 1))
    cases w 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- The seed bit `j` reconstructed from the trace `w`. -/
def initial (w : Nat → Bool) (j : Nat) : Bool := (columns (pack w (j + 1)) j).2.testBit 0

theorem initial_correct (w : Nat → Bool) (j : Nat) :
    initial w j = (canonical w (j + 1)).testBit j := by
  apply packed_initial_bit (N := j + 1) _ (by omega)
  intro t ht
  exact (pack_bit _ _ _ ht).trans ((canonical_spec w _).2 t ht).symm

theorem probe_correct (a : Nat → Bool) (n : Nat) : initial (tape a) (probe n) = bit a n :=
  initial_correct _ _

/-! ### Erasure of the first swap -/

theorem col_local {a b : Nat} {N : Nat} (h : ∀ t < N, a.testBit t = b.testBit t) :
    ∀ j t, j + t < N →
      (columns a j).2.testBit t = (columns b j).2.testBit t ∧
      (columns a j).1.testBit t = (columns b j).1.testBit t := by
  intro j
  induction j with
  | zero => intro t ht; exact ⟨h t (by omega), rfl⟩
  | succ j ih =>
    intro t ht
    obtain ⟨e, f⟩ := ih t (by omega)
    have g := (ih (t + 1) (by omega)).1
    constructor
    · simp only [columns, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
      rw [show 1 + t = t + 1 by omega, e, f, g]
    · exact e

theorem col_late {a b : Nat} {L : Nat} (h : ∀ t ≥ L, a.testBit t = b.testBit t) :
    ∀ j t, L ≤ t →
      (columns a j).2.testBit t = (columns b j).2.testBit t ∧
      (columns a j).1.testBit t = (columns b j).1.testBit t := by
  intro j
  induction j with
  | zero => intro t ht; exact ⟨h t ht, rfl⟩
  | succ j ih =>
    intro t ht
    obtain ⟨e, f⟩ := ih t ht
    have g := (ih (t + 1) (by omega)).1
    constructor
    · simp only [columns, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
      rw [show 1 + t = t + 1 by omega, e, f, g]
    · exact e

/-- The first 81 trace bits of a constant schedule. -/
def firstMask (v : Bool) : Nat := pack (tape (fun _ => v)) 81

theorem prefix_first (a : Nat → Bool) (t : Nat) (ht : t < 81) :
    tape a t = tape (fun _ => a 0) t := by
  unfold tape
  rw [show t / 98 = 0 by omega]

theorem swap_suffix {a b : Nat → Bool} (h : ∀ t > 0, a t = b t) (t : Nat) (ht : 11 ≤ t) :
    tape a t = tape b t := by
  unfold tape
  by_cases L : t / 98 = 0
  · have check : ∀ u v : Bool, ∀ i : Fin 87,
        ((rawBlock u)[i.val + 11]?).getD false = ((rawBlock v)[i.val + 11]?).getD false := by
      decide +kernel
    have e := check (a (t / 98)) (b (t / 98)) ⟨t % 98 - 11, by omega⟩
    rwa [show t % 98 - 11 + 11 = t % 98 by omega] at e
  · rw [h _ (by omega)]

set_option maxHeartbeats 0 in
theorem merge_small : ∀ u v : Bool, ∀ t : Fin 11,
    (columns (firstMask u) 70).2.testBit t.val = (columns (firstMask v) 70).2.testBit t.val ∧
    (columns (firstMask u) 70).1.testBit t.val = (columns (firstMask v) 70).1.testBit t.val := by
  decide +kernel

/-- An isolated first swap leaves the sideways inverse unchanged from depth 70 on, whatever the
later blocks. -/
theorem merge_columns {a b : Nat → Bool} (h : ∀ t > 0, a t = b t) {N : Nat} (hN : 81 ≤ N) :
    columns (pack (tape a) N) 70 = columns (pack (tape b) N) 70 := by
  have P (c : Nat → Bool) (t : Nat) (ht : t < 81) :
      (pack (tape c) N).testBit t = (firstMask (c 0)).testBit t :=
    (pack_bit N _ _ (by omega)).trans ((prefix_first c t ht).trans (pack_bit 81 _ _ ht).symm)
  have L (t : Nat) (ht : 11 ≤ t) : (pack (tape a) N).testBit t = (pack (tape b) N).testBit t := by
    by_cases hn : t < N
    · rw [pack_bit _ _ _ hn, pack_bit _ _ _ hn, swap_suffix h t ht]
    · have bounded := pack_lt N
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bounded _)
            (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bounded _)
            (Nat.pow_le_pow_right (by decide) (by omega)))]
  have H (t : Nat) :
      (columns (pack (tape a) N) 70).2.testBit t = (columns (pack (tape b) N) 70).2.testBit t ∧
      (columns (pack (tape a) N) 70).1.testBit t = (columns (pack (tape b) N) 70).1.testBit t := by
    by_cases ht : 11 ≤ t
    · exact col_late L 70 t ht
    · have A := col_local (P a) 70 t (by omega)
      have B := col_local (P b) 70 t (by omega)
      have C := merge_small (a 0) (b 0) ⟨t, by omega⟩
      exact ⟨A.1.trans (C.1.trans B.1.symm), A.2.trans (C.2.trans B.2.symm)⟩
  exact Prod.ext (Nat.eq_of_testBit_eq fun t => (H t).2) (Nat.eq_of_testBit_eq fun t => (H t).1)

theorem initial_from_longer (w : Nat → Bool) {N j : Nat} (h : j < N) :
    initial w j = (columns (pack w N) j).2.testBit 0 := by
  have P (t : Nat) (ht : t < j + 1) : (pack w (j + 1)).testBit t = (pack w N).testBit t :=
    (pack_bit _ _ _ ht).trans (pack_bit _ _ _ (by omega)).symm
  exact (col_local P j 0 (by omega)).1

/-- **The first swap is erased from depth 70.** Changing only the first choice changes no
reconstructed seed bit at an index `j ≥ 70`. -/
theorem eventually_same_reconstruction {a b : Nat → Bool} (h : ∀ t > 0, a t = b t) {j : Nat}
    (hj : 70 ≤ j) : initial (tape a) j = initial (tape b) j := by
  let N := max 81 (j + 1)
  have Le : 81 ≤ N := Nat.le_max_left _ _
  have Lj : j < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right _ _)
  rw [initial_from_longer _ Lj, initial_from_longer _ Lj]
  have E := merge_columns h Le
  have same (k : Nat) : columns (pack (tape a) N) (70 + k) = columns (pack (tape b) N) (70 + k) := by
    induction k with
    | zero => exact E
    | succ k ih =>
      rw [show 70 + (k + 1) = 70 + k + 1 by omega, columns, columns]
      exact congrArg (fun p : Nat × Nat => (p.2, (p.2 >>> 1) ^^^ (p.2 ||| p.1))) ih
  have equal := same (j - 70)
  rw [show 70 + (j - 70) = j by omega] at equal
  rw [equal]

theorem initial_of_canonical (w : Nat → Bool) {N j : Nat} (h : j < N) :
    initial w j = (canonical w N).testBit j := by
  rw [initial_from_longer _ h]
  exact packed_initial_bit (fun t ht => (pack_bit N w t ht).trans ((canonical_spec w N).2 t ht).symm) h

/-- A trace comes from a finite seed exactly when its reconstructed seed bits are eventually white. -/
theorem finite_iff_tail_white (w : Nat → Bool) :
    (∃ X, ∀ t, trace X t = w t) ↔ ∃ W, ∀ j ≥ W, initial w j = false := by
  constructor
  · rintro ⟨X, h⟩
    refine ⟨X + 1, fun j hj => ?_⟩
    rw [initial]
    exact (packed_initial_bit (fun t ht => (pack_bit (j + 1) w t ht).trans (h t).symm)
      (by omega : j < j + 1)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_trans (by omega : X < j) Nat.lt_two_pow_self))
  · rintro ⟨W, h⟩
    apply (finiteSeed_iff_stabilizes w).mpr
    refine ⟨W, fun N hN => Nat.eq_of_testBit_eq fun j => ?_⟩
    by_cases hj : j < W
    · rw [← initial_of_canonical w hj, ← initial_of_canonical w (by omega : j < N)]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (canonical_spec w W).1
        (Nat.pow_le_pow_right (by decide) (by omega)))]
      by_cases hlt : j < N
      · rw [← initial_of_canonical w hlt, h j (by omega)]
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (canonical_spec w N).1
          (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **The first swap does not decide finiteness.** Changing only the first choice keeps a finite
seed, in both directions. -/
theorem finite_invariant_first_swap {a b : Nat → Bool} (h : ∀ t > 0, a t = b t) :
    (∃ X, ∀ t, tr X t = tape a t) ↔ (∃ X, ∀ t, tr X t = tape b t) := by
  simp only [tr_eq_trace]
  rw [finite_iff_tail_white, finite_iff_tail_white]
  constructor <;> rintro ⟨W, hW⟩ <;> refine ⟨max W 70, fun j hj => ?_⟩
  · exact (eventually_same_reconstruction h (Nat.le_trans (Nat.le_max_right _ _) hj)).symm.trans
      (hW j (Nat.le_trans (Nat.le_max_left _ _) hj))
  · exact (eventually_same_reconstruction h (Nat.le_trans (Nat.le_max_right _ _) hj)).trans
      (hW j (Nat.le_trans (Nat.le_max_left _ _) hj))

/-- Finite seeds for the two versions of the first block. -/
def seedA : Nat := 35564144067084106565279957270
def seedB : Nat := 35564143992772014725016813910

set_option maxHeartbeats 0 in
/-- **Finite swap witness.** `seedA` has the first block `block false` and `seedB` the first block
`block true` (98 ticks each); their traces differ at the tick `10`, and their rows are equal at the
tick `11`. -/
theorem finite_swap_witness :
    (∀ i : Fin 98, tr seedA i.val = tape (fun _ => false) i.val ∧
                   tr seedB i.val = tape (fun _ => true) i.val) ∧
    tr seedA 10 ≠ tr seedB 10 ∧ iter F 11 seedA = iter F 11 seedB := by
  decide +kernel

/-- After the tick 11 the two seeds have the same row forever. -/
theorem finite_swap_merges_forever (n : Nat) : iter F (11 + n) seedA = iter F (11 + n) seedB := by
  rw [iterAdd, iterAdd, finite_swap_witness.2.2]

end Rule30PeriodTwoSwapBlocks
end Ruliology.CellularAutomata
