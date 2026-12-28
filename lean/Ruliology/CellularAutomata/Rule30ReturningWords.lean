module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsRepeats
public import Ruliology.CellularAutomata.Rule30Certificates.BandWordsFour
public import Ruliology.CellularAutomata.Rule30Certificates.BandWords0000
public import Ruliology.CellularAutomata.Rule30Certificates.BandWords1111
public import Ruliology.CellularAutomata.Rule30Certificates.BandWordsThree

/-!
# Every word of four colors returns in every band of 58 columns

For every configuration of rule 30 with a leftmost black cell:

* `word_returns`: for each word of at most four colors, every band of 58 neighboring columns has a column that reads the word in
  consecutive ticks, infinitely often. The column may depend on the word.
* `one_column_reads_seven`: every band of 50 neighboring columns has one column that reads all words of three colors except possibly
  `111`, infinitely often.

Nothing is assumed about periods. The method is Jen's argument with levels for the windows of two neighboring columns
(`Rule30BandWords`); the levels are in the modules `Rule30Certificates.BandWords*`. `Rule30TemporalPairs` has the words of two colors,
and four of the words of three colors, in one of five columns. `Rule30SilentColumns` shows why the length is limited: without a leftmost black cell, a configuration without periodic
columns may never show some words of six colors.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ReturningWords

open Rule30Realization (evol)
open Rule30BandWords
open Rule30TemporalPairs.RepeatBand (CofinalTriple run_ends_of_doubles)

/-- **Every word of at most four colors returns.** Let `x` have a leftmost black cell. For each word `u` of at most four colors, every band
of 58 neighboring columns has a column that reads `u` at arbitrarily late ticks. -/
theorem word_returns {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (u : List Bool) (hu : u.length ≤ 4) (i : Int) :
    ∃ j : Nat, j < 58 ∧ ∀ T : Nat, ∃ t, T ≤ t ∧ ∀ k, k < u.length → evol x (t+k) (i+j) = u.getD k false := by
  have four : ∀ a b c d : Bool, ReadsIn 58 1 (fun _ => [a, b, c, d]) := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d
    · exact reads_0000.mono (by decide)
    · exact reads_0001.mono (by decide)
    · exact reads_0010.mono (by decide)
    · exact reads_0011.mono (by decide)
    · exact reads_0100.mono (by decide)
    · exact reads_0101.mono (by decide)
    · exact reads_0110.mono (by decide)
    · exact reads_0111.mono (by decide)
    · exact reads_1000.mono (by decide)
    · exact reads_1001.mono (by decide)
    · exact reads_1010.mono (by decide)
    · exact reads_1011.mono (by decide)
    · exact reads_1100.mono (by decide)
    · exact reads_1101.mono (by decide)
    · exact reads_1110.mono (by decide)
    · exact reads_1111.mono (by decide)
  obtain ⟨j, hj, h⟩ := four (u.getD 0 false) (u.getD 1 false) (u.getD 2 false) (u.getD 3 false) hlo hzero i
  refine ⟨j, hj, fun T => ?_⟩
  obtain ⟨t, ht, e⟩ := h 0 (by decide) T
  refine ⟨t, ht, fun k hk => (e k (Nat.lt_of_lt_of_le hk hu)).trans ?_⟩
  match k, Nat.lt_of_lt_of_le hk hu with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- **One column for seven words.** Let `x` have a leftmost black cell. Every band of 50 neighboring columns has one column that reads each
word of three colors other than `111` at arbitrarily late ticks. -/
theorem one_column_reads_seven {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) :
    ∃ j : Nat, j < 50 ∧ ∀ a b c : Bool, (a && b && c) = false → ∀ T : Nat, ∃ t, T ≤ t ∧
      evol x t (i+j) = a ∧ evol x (t+1) (i+j) = b ∧ evol x (t+2) (i+j) = c := by
  obtain ⟨j, hj, h⟩ := reads_Three hlo hzero i
  have white : CofinalTriple (evol x) (i+j) false false false := fun T =>
    let ⟨t, ht, e⟩ := h 0 (by decide) T
    ⟨t, ht, e 0 (by decide), e 1 (by decide), e 2 (by decide)⟩
  have ends := run_ends_of_doubles (f := evol x) (i := i+j) fun b T => match b with
    | false => let ⟨t, ht, e0, e1, _⟩ := white T; ⟨t, ht, e0, e1⟩
    | true => let ⟨t, ht, e⟩ := h 1 (by decide) T; ⟨t, ht, e 0 (by decide), e 1 (by decide)⟩
  refine ⟨j, hj, fun a b c habc => ?_⟩
  cases a <;> cases b <;> cases c
  · exact white
  · exact (ends false).2
  · exact fun T => let ⟨t, ht, e⟩ := h 2 (by decide) T; ⟨t, ht, e 0 (by decide), e 1 (by decide), e 2 (by decide)⟩
  · exact (ends true).1
  · exact (ends false).1
  · exact fun T => let ⟨t, ht, e⟩ := h 3 (by decide) T; ⟨t, ht, e 0 (by decide), e 1 (by decide), e 2 (by decide)⟩
  · exact (ends true).2
  · exact Bool.noConfusion habc

end Ruliology.CellularAutomata.Rule30ReturningWords
