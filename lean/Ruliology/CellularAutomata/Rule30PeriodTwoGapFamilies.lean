module

public import Ruliology.CellularAutomata.Rule30PeriodTwoGE6Exclusions

/-!
# Rule 30, period 2: infinite gap-word families from one strip certificate

The period-2 exclusions of `Rule30PeriodTwoExclusions`, `Rule30PeriodTwoQuintupleExclusions`,
`Rule30PeriodTwoGE6Exclusions` and `Rule30PeriodTwoPure35Exclusions` each forbid one gap word,
with one kernel computation per word. This module forbids infinite families of gap words with one
certificate whose size does not depend on the word.

The strip simulation of `Rule30PeriodTwoGE6Exclusions` (`runStep4Opt`) maps a set `S` of width-`W`
windows to the windows reachable after a block of kick bits. Since only membership of the true
window is tracked (`runStep4Opt_hits`), a set `I` is a certificate for a whole language as soon as

* the windows reachable after a prefix `5 :: a` lie in `I`,
* each loop word `c` maps `I` into `I`, and
* the end word `d` maps `I` to the empty set.

Then no right half `R` reads `gapWord (5 :: a ++ c₁ ++ ⋯ ++ cₖ ++ d)` from any step `s ≥ 1`
(`not_reads_of_invariant`), whatever `k` and the loops chosen.

The instance is the set `gate5Set` of width-14 windows after the gap word `[5, 5, 5]`
(212 windows). It is mapped into itself by the gap `[5]` and by every gap word `3ʲ 5 5`; the runs of
`3` stabilise after five steps (`run3Set`, `run3_stable`), so the infinitely many loops `3ʲ 5 5` are
checked by six kernel computations (`gate_loop_invariant`). The ends `[3, 5, 5, 2]` and
`[3, 3, 5, 3]` empty it. Hence, for every right half and every `s ≥ 1`, no word of the language

  `555 · (5 | 3ʲ55)* · (3552 | 3353)`

is read (`not_reads_gate5_family`); for instance `555 · (355)ᵏ · 3552` for every `k`
(`not_reads_555_355pow_3552`).

The second instance, on strips of width 18, is the set `loop35555Set` of 647 windows: the windows
after `[5, 3, 5]` and their images under the loop `[3, 5, 5, 5, 5]`, which maps the set into itself.
It excludes `535 · (35555)ᵏ · d` for every `k` and `d` one of `2`, `552`, `3553`, `3533`
(`not_reads_535_35555pow`), with four kernel computations for all `k`.

Like the single-word exclusions `not_reads_535552_of_pos` and `not_reads_5245524_of_pos`, these
are local statements for an arbitrary right half: no `AltFrom T`, `FinSupp` or `NoSeed`
hypothesis is used.

Since the families are excluded from every step `s ≥ 1`, they enter the period-2 language with no
backward extension: `GE2FamilyWords` is `GE2ThirtyWords` with every word of both families avoided,
late traces under `AltFrom T` lie in it (`lang_GE2FamilyWords`), and `NoSeedGE2FamilyWords`
excludes eventual period 2 (`not_eventually_period_two_of_noSeed_GE2FamilyWords`). The new
language is strictly smaller: the infinite trace `sepTraceFamily`, with gaps
`5, 5, 3, 5, 3, 5, 5, 5, 5, 2, 5, 2, 2, 2, …`, lies in `GE2ThirtyWords` at every horizon but reads
`535 · 35555 · 2` (`strict_refinement_GE2FamilyWords_lt_GE2ThirtyWords`).
`NoSeedGE2FamilyWords` and period 2 remain open.
-/

@[expose] public section

set_option maxRecDepth 200000

namespace Ruliology.CellularAutomata
namespace Rule30PeriodTwoGapFamilies

open Rule30Ether (drv)
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoSideways (u)
open Rule30GateTrapWords (gapWord Reads)
open Rule30PeriodTwoExclusions (encOddW)
open Rule30PeriodTwoGE6Exclusions (keyW runStep4Opt runStep4Opt_hits runStep4Opt_append warm4G5
  warm4G5_hits testBit_eq_of_lor_eq false_of_beq_zero)

/-! ### Gap words as a leading kick followed by blocks -/

/-- The kick bits after the leading kick: gap `g` is `g - 1` white ticks and one kick. -/
def blocks : List Nat → List Bool
  | [] => []
  | g :: gs => List.replicate (g - 1) false ++ true :: blocks gs

theorem gapWord_eq_blocks : ∀ gs : List Nat, gapWord gs = true :: blocks gs
  | [] => rfl
  | g :: gs => by simp [gapWord, blocks, gapWord_eq_blocks gs]

theorem blocks_append : ∀ p q : List Nat, blocks (p ++ q) = blocks p ++ blocks q
  | [], _ => rfl
  | g :: gs, q => by simp [blocks, blocks_append gs q]

theorem blocks_flatten_cons (c : List Nat) (xs : List (List Nat)) :
    blocks (c :: xs).flatten = blocks c ++ blocks xs.flatten := by
  simp [List.flatten_cons, blocks_append]

theorem reads_append_left {v : Nat → Bool} {s : Nat} {p q : List Bool} (h : Reads v s (p ++ q)) :
    Reads v s p := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi]

theorem reads_shift {v : Nat → Bool} {s s' : Nat} {w : List Bool} (h : Reads v s w) (e : s = s') :
    Reads v s' w := e ▸ h

theorem reads_append_right {v : Nat → Bool} {s : Nat} {p q : List Bool} (h : Reads v s (p ++ q)) :
    Reads v (s + p.length) q := by
  have := Rule30GateTrapWords.reads_drop h p.length
  simpa using this

/-! ### Certificates -/

/-- `S` contains the width-`W` window of the right half `R` at the odd tick `2 t + 1`. -/
def Hit (W S : Nat) (R : Nat → Bool) (t : Nat) : Prop :=
  S.testBit (keyW W (encOddW W (drv altCol R (2 * t + 1)))) = true

theorem hit_run {W : Nat} (hW : 5 ≤ W) {S : Nat} {R : Nat → Bool} {t : Nat} {bs : List Bool}
    (h : Hit W S R t) (hr : Reads (u R) (t + 1) bs) :
    Hit W (runStep4Opt W S bs) R (t + bs.length) :=
  runStep4Opt_hits W hW R bs t S h (fun i hi => hr i hi)

theorem hit_sub {W S I : Nat} {R : Nat → Bool} {t : Nat} (h : Hit W S R t)
    (hsub : Nat.lor S I = I) : Hit W I R t :=
  testBit_eq_of_lor_eq hsub h

/-- An invariant set stays hit along any sequence of loop words. -/
theorem hit_loops {W : Nat} (hW : 5 ≤ W) {I : Nat} {R : Nat → Bool} :
    ∀ (xs : List (List Nat)) (t : Nat),
      (∀ c ∈ xs, Nat.lor (runStep4Opt W I (blocks c)) I = I) →
      Hit W I R t → Reads (u R) (t + 1) (blocks xs.flatten) →
      Hit W I R (t + (blocks xs.flatten).length)
  | [], t, _, h, _ => by simpa [blocks] using h
  | c :: xs, t, hinv, h, hr => by
    rw [blocks_flatten_cons] at hr ⊢
    have h1 := hit_sub (hit_run hW h (reads_append_left hr)) (hinv c (by simp))
    have h2 := hit_loops hW xs (t + (blocks c).length) (fun c' hc' => hinv c' (by simp [hc']))
      h1 (by simpa [Nat.add_right_comm] using reads_append_right hr)
    simpa [Nat.add_assoc] using h2

/-- **One certificate for a language of gap words.** If the windows after the prefix `5 :: a`
lie in `I`, every loop word maps `I` into itself, and the end word `d` empties `I`, then no right
half reads `5 :: a`, then any sequence of loop words, then `d`, from a step `s ≥ 1`. -/
theorem not_reads_of_invariant {W : Nat} (hW : 7 ≤ W) (I : Nat) (a : List Nat)
    (hstart : Nat.lor (runStep4Opt W (warm4G5 W) (blocks (5 :: a))) I = I)
    {xs : List (List Nat)} (hxs : ∀ c ∈ xs, Nat.lor (runStep4Opt W I (blocks c)) I = I)
    {d : List Nat} (hd : runStep4Opt W I (blocks d) = 0)
    (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord (5 :: a ++ xs.flatten ++ d)) := by
  intro hr
  have hw : gapWord (5 :: a ++ xs.flatten ++ d) =
      true :: (blocks (5 :: a) ++ (blocks xs.flatten ++ blocks d)) := by
    rw [gapWord_eq_blocks]; simp [blocks, blocks_append]
  rw [hw] at hr
  have hwarm : Hit W (warm4G5 W) R s := by
    apply warm4G5_hits hW hs R ((blocks a) ++ (blocks xs.flatten ++ blocks d))
    simpa [blocks, List.append_assoc] using hr
  have htail : Reads (u R) (s + 1) (blocks (5 :: a) ++ (blocks xs.flatten ++ blocks d)) := by
    have := Rule30GateTrapWords.reads_drop hr 1
    simpa using this
  have h1 := hit_sub (hit_run (by omega) hwarm (reads_append_left htail)) hstart
  have htail2 := reads_append_right htail
  have h2 := hit_loops (by omega) xs _ hxs h1
    (reads_shift (reads_append_left htail2) (by omega))
  have h3 := hit_run (by omega) h2 (reads_shift (reads_append_right htail2) (by omega))
  rw [hd] at h3
  exact absurd h3 (by simp [Hit])

/-! ### The gate-5 family on strips of width 14 -/

/-- The width-14 windows reachable after reading the gap word `[5, 5, 5]` (212 windows). -/
def gate5Set : Nat := runStep4Opt 14 (warm4G5 14) (blocks [5, 5, 5])

/-- The windows after `[5, 5, 5]` and five gaps `3`; further gaps `3` fix it. -/
def run3Set : Nat := runStep4Opt 14 gate5Set (blocks [3, 3, 3, 3, 3])

/-- The kernel checks: the loops `5` and `3ʲ 5 5` for `j ≤ 4` and after the stable run, the
stable run of `3`, and the two ends. -/
theorem gate5_checks :
    Nat.lor (runStep4Opt 14 gate5Set (blocks [5])) gate5Set = gate5Set ∧
    Nat.lor (runStep4Opt 14 gate5Set (blocks [5, 5])) gate5Set = gate5Set ∧
    Nat.lor (runStep4Opt 14 gate5Set (blocks [3, 5, 5])) gate5Set = gate5Set ∧
    Nat.lor (runStep4Opt 14 gate5Set (blocks [3, 3, 5, 5])) gate5Set = gate5Set ∧
    Nat.lor (runStep4Opt 14 gate5Set (blocks [3, 3, 3, 5, 5])) gate5Set = gate5Set ∧
    Nat.lor (runStep4Opt 14 gate5Set (blocks [3, 3, 3, 3, 5, 5])) gate5Set = gate5Set ∧
    runStep4Opt 14 run3Set (blocks [3]) = run3Set ∧
    Nat.lor (runStep4Opt 14 run3Set (blocks [5, 5])) gate5Set = gate5Set ∧
    runStep4Opt 14 gate5Set (blocks [3, 5, 5, 2]) = 0 ∧
    runStep4Opt 14 gate5Set (blocks [3, 3, 5, 3]) = 0 := by
  decide +kernel

theorem run3_stable (j : Nat) :
    runStep4Opt 14 gate5Set (blocks (List.replicate (j + 5) 3)) = run3Set := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show List.replicate (j + 1 + 5) 3 = List.replicate (j + 5) 3 ++ [3] by
        rw [show j + 1 + 5 = (j + 5) + 1 by omega, List.replicate_succ']]
    rw [blocks_append, runStep4Opt_append, ih]
    exact gate5_checks.2.2.2.2.2.2.1

/-- A loop of the gate-5 family: the gap `5`, or `j` gaps `3` followed by `5, 5`. -/
def GateLoop (c : List Nat) : Prop := c = [5] ∨ ∃ j, c = List.replicate j 3 ++ [5, 5]

theorem gate_loop_invariant {c : List Nat} (hc : GateLoop c) :
    Nat.lor (runStep4Opt 14 gate5Set (blocks c)) gate5Set = gate5Set := by
  obtain h | ⟨j, rfl⟩ := hc
  · subst h; exact gate5_checks.1
  · rw [blocks_append, runStep4Opt_append]
    match j with
    | 0 => exact gate5_checks.2.1
    | 1 => exact gate5_checks.2.2.1
    | 2 => exact gate5_checks.2.2.2.1
    | 3 => exact gate5_checks.2.2.2.2.1
    | 4 => exact gate5_checks.2.2.2.2.2.1
    | k + 5 => rw [run3_stable k]; exact gate5_checks.2.2.2.2.2.2.2.1

/-- **The gate-5 family.** For every right half `R` and step `s ≥ 1`, no gap word of the
language `555 · (5 | 3ʲ55)* · (3552 | 3353)` is read: one certificate (`gate5Set`) for infinitely
many words. -/
theorem not_reads_gate5_family (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (xs : List (List Nat)) (hxs : ∀ c ∈ xs, GateLoop c)
    (d : List Nat) (hd : d = [3, 5, 5, 2] ∨ d = [3, 3, 5, 3]) :
    ¬ Reads (u R) s (gapWord ([5, 5, 5] ++ xs.flatten ++ d)) := by
  have hend : runStep4Opt 14 gate5Set (blocks d) = 0 := by
    rcases hd with rfl | rfl
    · exact gate5_checks.2.2.2.2.2.2.2.2.1
    · exact gate5_checks.2.2.2.2.2.2.2.2.2
  exact not_reads_of_invariant (W := 14) (by decide) gate5Set [5, 5] (by apply Nat.eq_of_testBit_eq; intro i; simp [gate5Set])
    (fun c hc => gate_loop_invariant (hxs c hc)) hend R hs

/-- The one-parameter subfamily `555 · (355)ᵏ · 3552`. -/
theorem not_reads_555_355pow_3552 (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) (k : Nat) :
    ¬ Reads (u R) s (gapWord ([5, 5, 5] ++ (List.replicate k [3, 5, 5]).flatten ++ [3, 5, 5, 2])) :=
  not_reads_gate5_family R hs _ (fun c hc => by
    rw [List.eq_of_mem_replicate hc]; exact Or.inr ⟨1, rfl⟩) _ (Or.inl rfl)

theorem blocks_355_length (k : Nat) :
    (blocks (List.replicate k [3, 5, 5]).flatten).length = 13 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, blocks_append, List.length_append, ih]
    simp [blocks]; omega

/-- The family is infinite: its words `555 · (355)ᵏ · 3552` are pairwise distinct. -/
theorem gate5_family_injective :
    Function.Injective fun k : Nat =>
      gapWord ([5, 5, 5] ++ (List.replicate k [3, 5, 5]).flatten ++ [3, 5, 5, 2]) := by
  intro k l h
  have := congrArg List.length h
  simp only [gapWord_eq_blocks, blocks_append, List.length_cons, List.length_append,
    blocks_355_length] at this
  simp [blocks] at this
  omega

/-! ### The `35555` family on strips of width 18 -/

/-- The width-18 windows after `[5, 3, 5]`, together with their images under the loop
`[3, 5, 5, 5, 5]` (647 windows). -/
def loop35555Set : Nat :=
  let S := runStep4Opt 18 (warm4G5 18) (blocks [5, 3, 5])
  Nat.lor S (runStep4Opt 18 S (blocks [3, 5, 5, 5, 5]))

theorem loop35555_checks :
    Nat.lor (runStep4Opt 18 (warm4G5 18) (blocks (5 :: [3, 5]))) loop35555Set = loop35555Set ∧
    Nat.lor (runStep4Opt 18 loop35555Set (blocks [3, 5, 5, 5, 5])) loop35555Set = loop35555Set ∧
    runStep4Opt 18 loop35555Set (blocks [2]) = 0 ∧
    runStep4Opt 18 loop35555Set (blocks [5, 5, 2]) = 0 ∧
    runStep4Opt 18 loop35555Set (blocks [3, 5, 5, 3]) = 0 ∧
    runStep4Opt 18 loop35555Set (blocks [3, 5, 3, 3]) = 0 := by
  decide +kernel

/-- **The `35555` family.** For every right half `R`, step `s ≥ 1` and `k`, the gap word
`535 · (35555)ᵏ · d` is not read, for `d` one of `2`, `552`, `3553`, `3533`. -/
theorem not_reads_535_35555pow (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) (k : Nat)
    (d : List Nat) (hd : d = [2] ∨ d = [5, 5, 2] ∨ d = [3, 5, 5, 3] ∨ d = [3, 5, 3, 3]) :
    ¬ Reads (u R) s (gapWord ([5, 3, 5] ++ (List.replicate k [3, 5, 5, 5, 5]).flatten ++ d)) := by
  have hend : runStep4Opt 18 loop35555Set (blocks d) = 0 := by
    rcases hd with rfl | rfl | rfl | rfl
    · exact loop35555_checks.2.2.1
    · exact loop35555_checks.2.2.2.1
    · exact loop35555_checks.2.2.2.2.1
    · exact loop35555_checks.2.2.2.2.2
  exact not_reads_of_invariant (W := 18) (by decide) loop35555Set [3, 5] loop35555_checks.1
    (fun c hc => by rw [List.eq_of_mem_replicate hc]; exact loop35555_checks.2.1) hend R hs

/-! ### The families in the period-2 language -/

section Language

open Rule30Jen Rule30Prize
open Rule30PeriodTwoExclusions (cellRight cell_eq_drv_altCol kickOfLeft AvoidsWordBefore)
open Rule30PeriodTwoWidth13 (tr rowNat tr_rowNat alt_guard AltFrom)
open Rule30PeriodTwoGE6Exclusions (GE2ThirtyWords NoSeedGE2ThirtyWords lang_GE2ThirtyWords
  exists_white_m1_after)

/-- The gap words of the two families: `555 · (5 | 3ʲ55)* · (3552 | 3353)` and
`535 · (35555)ᵏ · (2 | 552 | 3553 | 3533)`. -/
def FamilyGapWord (w : List Bool) : Prop :=
  (∃ (xs : List (List Nat)) (d : List Nat), (∀ c ∈ xs, GateLoop c) ∧ (d = [3, 5, 5, 2] ∨ d = [3, 3, 5, 3]) ∧
      w = gapWord ([5, 5, 5] ++ xs.flatten ++ d)) ∨
  (∃ (k : Nat) (d : List Nat), (d = [2] ∨ d = [5, 5, 2] ∨ d = [3, 5, 5, 3] ∨ d = [3, 5, 3, 3]) ∧
      w = gapWord ([5, 3, 5] ++ (List.replicate k [3, 5, 5, 5, 5]).flatten ++ d))

theorem not_reads_family (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) {w : List Bool}
    (hw : FamilyGapWord w) : ¬ Reads (u R) s w := by
  rcases hw with ⟨xs, d, hxs, hd, rfl⟩ | ⟨k, d, hd, rfl⟩
  · exact not_reads_gate5_family R hs xs hxs d hd
  · exact not_reads_535_35555pow R hs k d hd

/-- `GE2ThirtyWords` with, in addition, every word of both families avoided: a language with an
infinite set of forbidden words. -/
def GE2FamilyWords (b : Nat → Bool) (m : Nat) : Prop :=
  GE2ThirtyWords b m ∧ ∀ w, FamilyGapWord w → AvoidsWordBefore b m w

/-- Open hypothesis: no finite left seed keeps all its trace prefixes in `GE2FamilyWords`. -/
def NoSeedGE2FamilyWords : Prop := ∀ X : Nat, ¬ ∀ m, GE2FamilyWords (tr X) m

theorem GE2FamilyWords_imp_GE2ThirtyWords {b : Nat → Bool} {m : Nat}
    (h : GE2FamilyWords b m) : GE2ThirtyWords b m := h.1

theorem noSeed_GE2FamilyWords_of_noSeed_GE2ThirtyWords (h : NoSeedGE2ThirtyWords) :
    NoSeedGE2FamilyWords :=
  fun X hall => h X fun m => (hall m).1

/-- Under alternation, the kick at the white step `2 n + 1` is the sideways bit `u`. -/
theorem kick_eq_u {T : Nat} (hT : AltFrom T) (n : Nat) :
    (!cell (T + 2 * n + 1) (-1)) = u (cellRight T) n := by
  rw [← Rule30PeriodTwo.p1_odd hT n, show T + 2 * n + 1 = T + (2 * n + 1) by omega]
  exact cell_eq_drv_altCol hT (2 * n + 1) 1

/-- **Eventual `GE2FamilyWords` membership under `AltFrom T`.** Every late left trace starting at a
white cell of column `-1` avoids every word of both families, for all prefix lengths. -/
theorem lang_GE2FamilyWords (T : Nat) (hT : AltFrom T) :
    ∃ K, ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) = false →
      ∀ m, GE2FamilyWords (fun s => cell (T + 2 * k0 + 1 + s) (-1)) m := by
  obtain ⟨K, hK⟩ := lang_GE2ThirtyWords T hT
  refine ⟨K + 1, fun k0 hk0 hw m => ⟨hK k0 (by omega) hw m, fun w hfam j _ hr => ?_⟩⟩
  apply not_reads_family (cellRight T) (s := k0 + j) (by omega) hfam
  intro i hi
  have h := hr i hi
  dsimp only [kickOfLeft] at h
  rw [show T + 2 * k0 + 1 + 2 * (j + i) = T + 2 * (k0 + j + i) + 1 by omega, kick_eq_u hT] at h
  exact h

/-- **`NoSeed` reduction with an infinite set of forbidden words.** If no finite left seed stays
in `GE2FamilyWords` for ever, the center column of single-cell Rule 30 is not eventually
2-periodic. -/
theorem not_eventually_period_two_of_noSeed_GE2FamilyWords (h : NoSeedGE2FamilyWords) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t := by
  rintro ⟨T0, hp⟩
  obtain ⟨T, hT⟩ := Rule30PeriodTwo.normalize hp
  obtain ⟨K, hK⟩ := lang_GE2FamilyWords T hT
  obtain ⟨k0, hk0, hw⟩ := exists_white_m1_after T hT K
  apply h (rowNat (T + 2 * k0 + 1))
  intro m
  have hfun : tr (rowNat (T + 2 * k0 + 1)) = fun s => cell (T + 2 * k0 + 1 + s) (-1) :=
    funext (tr_rowNat _ (alt_guard hT k0))
  rw [hfun]
  exact hK k0 hk0 hw m

end Language

/-! ### The families cut the 30-word language -/

section Separation

open Rule30PeriodTwoExclusions (kickOfLeft AvoidsWordBefore)
open Rule30PeriodTwoWidth13 (GE2 run run_succ)
open Rule30PeriodTwoGE6Exclusions (GE2ThirtyWords thirtyExcludedGapWords)

/-- An infinite left trace with gaps `5, 5, 3, 5, 3, 5, 5, 5, 5, 2, 5, 2, 2, 2, …` (white cells at the
even times `0, 10, 20, 26, 36, 42, 52, 62, 72, 82, 86` and `96 + 4 i`). From the kick `5` it reads
the family word `535 · 35555 · 2`. -/
def sepTraceFamily (t : Nat) : Bool :=
  decide (t ≠ 0 ∧ t ≠ 10 ∧ t ≠ 20 ∧ t ≠ 26 ∧ t ≠ 36 ∧ t ≠ 42 ∧ t ≠ 52 ∧ t ≠ 62 ∧ t ≠ 72 ∧
    t ≠ 82 ∧ t ≠ 86 ∧ (t < 96 ∨ (t - 96) % 4 ≠ 0))

theorem sepTraceFamily_kick_tail {j : Nat} (hj : 48 ≤ j) :
    kickOfLeft sepTraceFamily j = decide (j % 2 = 0) := by
  unfold kickOfLeft sepTraceFamily
  by_cases hm : j % 2 = 0
  · have h4 : (2 * j - 96) % 4 = 0 := by omega
    simp [hm, h4]; omega
  · have h4 : (2 * j - 96) % 4 ≠ 0 := by omega
    simp [hm, h4]; omega

theorem sepTraceFamily_run_ge100 :
    ∀ k, run 1 (fun s => s % 2 == 0 && !sepTraceFamily s) 10 (100 + k) = some (20 + k % 4) := by
  intro k
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [show 100 + (k + 1) = (100 + k) + 1 by omega, run_succ, ih]
    dsimp [Option.bind]
    have hkick : ((100 + k + 1) % 2 == 0 && !sepTraceFamily (100 + k + 1)) =
        decide ((k + 1) % 4 = 0) := by
      unfold sepTraceFamily
      by_cases hm4 : (k + 1) % 4 = 0
      · have hm2 : (100 + k + 1) % 2 = 0 := by omega
        simp [hm4, hm2]; omega
      · by_cases hm2 : (100 + k + 1) % 2 = 0
        · simp [hm4, hm2]; omega
        · have hm2b : ((100 + k + 1) % 2 == 0) = false := by simp; omega
          simp [hm4, hm2b]
    rw [hkick]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
    · rw [h, show (k + 1) % 4 = 1 by omega]; decide
    · rw [h, show (k + 1) % 4 = 2 by omega]; decide
    · rw [h, show (k + 1) % 4 = 3 by omega]; decide
    · rw [h, show (k + 1) % 4 = 0 by omega]; decide

theorem sepTraceFamily_prefix_checks :
    (List.range 100).all (fun j =>
      (run 1 (fun s => s % 2 == 0 && !sepTraceFamily s) 10 j).isSome) = true ∧
    (List.range 48).all (fun j => sepTraceFamily (2 * j) || sepTraceFamily (2 * j + 2)) = true ∧
    thirtyExcludedGapWords.all (fun w =>
      (List.range 48).all (fun j =>
        (List.range w.length).any (fun i =>
          kickOfLeft sepTraceFamily (j + i) != w.getD i false))) = true ∧
    thirtyExcludedGapWords.all (fun w =>
      (w.getD 0 false == true) &&
      ((List.range w.length).any (fun i => w.getD i false != decide (i % 2 = 0)))) = true ∧
    (List.range 39).all (fun i =>
      kickOfLeft sepTraceFamily (5 + i) == (gapWord [5, 3, 5, 3, 5, 5, 5, 5, 2]).getD i false) = true ∧
    (gapWord [5, 3, 5, 3, 5, 5, 5, 5, 2]).length = 39 := by
  decide +kernel

theorem sepTraceFamily_GE2ThirtyWords (m : Nat) : GE2ThirtyWords sepTraceFamily m := by
  obtain ⟨hrun, hpair, hpre, hnon2, -, -⟩ := sepTraceFamily_prefix_checks
  refine ⟨⟨⟨fun _ => rfl, fun j _ => ?_, fun j _ => ?_⟩, fun j _ => ?_⟩, fun w hw j _ hr => ?_⟩
  · unfold sepTraceFamily; simp; omega
  · by_cases h48 : 48 ≤ j
    · unfold sepTraceFamily; simp; omega
    · exact List.all_eq_true.mp hpair j (List.mem_range.mpr (by omega))
  · by_cases hlt : j < 100
    · exact List.all_eq_true.mp hrun j (List.mem_range.mpr hlt)
    · rw [show j = 100 + (j - 100) by omega, sepTraceFamily_run_ge100]; rfl
  · by_cases hj : j < 48
    · obtain ⟨i, hi, hne⟩ := List.any_eq_true.mp
        (List.all_eq_true.mp (List.all_eq_true.mp hpre w hw) j (List.mem_range.mpr hj))
      rw [hr i (List.mem_range.mp hi)] at hne; simp at hne
    · have hw2 := List.all_eq_true.mp hnon2 w hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hw2
      obtain ⟨hw0, hany⟩ := hw2
      obtain ⟨i, hi, hne⟩ := List.any_eq_true.mp hany
      have hilen := List.mem_range.mp hi
      have hlen : 0 < w.length := by omega
      have hk0 := hr 0 hlen
      rw [Nat.add_zero, hw0, sepTraceFamily_kick_tail (by omega)] at hk0
      have hki := hr i hilen
      rw [sepTraceFamily_kick_tail (by omega)] at hki
      have hj2 : j % 2 = 0 := by simpa using hk0
      have hpar : decide ((j + i) % 2 = 0) = decide (i % 2 = 0) := by
        by_cases hi2 : i % 2 = 0
        · simp [hi2]; omega
        · simp [hi2]; omega
      rw [hpar] at hki
      rw [← hki] at hne; simp at hne

theorem sepTraceFamily_not_GE2FamilyWords : ¬ GE2FamilyWords sepTraceFamily 44 := by
  intro ⟨_, havoid⟩
  obtain ⟨-, -, -, -, hread, hlen⟩ := sepTraceFamily_prefix_checks
  have hfam : FamilyGapWord (gapWord [5, 3, 5, 3, 5, 5, 5, 5, 2]) :=
    Or.inr ⟨1, [2], Or.inl rfl, rfl⟩
  apply havoid _ hfam 5 (by rw [hlen]; decide)
  intro i hi
  rw [hlen] at hi
  simpa using List.all_eq_true.mp hread i (List.mem_range.mpr hi)

/-- **The families are a strict refinement.** `GE2FamilyWords` implies `GE2ThirtyWords`, and an
infinite trace lies in `GE2ThirtyWords` at every horizon but leaves `GE2FamilyWords`. -/
theorem strict_refinement_GE2FamilyWords_lt_GE2ThirtyWords :
    (∀ b m, GE2FamilyWords b m → GE2ThirtyWords b m) ∧
    ∃ b, (∀ m, GE2ThirtyWords b m) ∧ ¬ (∀ m, GE2FamilyWords b m) :=
  ⟨fun _ _ h => h.1, ⟨sepTraceFamily, sepTraceFamily_GE2ThirtyWords,
    fun hall => sepTraceFamily_not_GE2FamilyWords (hall 44)⟩⟩

end Separation

end Rule30PeriodTwoGapFamilies
end Ruliology.CellularAutomata
