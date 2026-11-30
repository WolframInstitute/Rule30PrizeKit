module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsDichotomy
public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsControl
public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsRunWindows
public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsWhiteRuns
public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsFlanks

/-!
# Rule 30: five columns suffice for all four temporal pairs

`RepeatBand.CofinalPair f i a b` says that column `i` reads `a` at some tick and `b` at the next, after every cutoff;
`FiveColumnDichotomy.PairLag x i L` that columns `i` and `i + 1` eventually agree with themselves `L` ticks later.

* `five_or_lag`: for every row and every five consecutive columns, one fixed column reads `00`, `01`, `10` and `11`
  cofinally, or an adjacent pair starting at offset 0, 1 or 2 has lag 45. For a row with a leftmost black cell
  Jen's theorem rules out the second, and `pairs_and_run_ends` adds the four triples `001`, `011`, `100`, `110` at
  the same site.
* `aperiodic_control`: five is sharp among rows with every column aperiodic. Every prescribed initial tail on sites
  5 and east extends to a row with black cells arbitrarily far west, no eventually periodic column, and the
  repeats `11`, `00`, `00`, `11` missing for ever at sites 0 to 3. Four columns for rows with a leftmost black cell
  are open.
* `repeats_at_left_edge`, `onsets_at_left_edge`, `four_triples_at_left_edge`, `all_four_by`, `four_triples_by`:
  finite windows for rows with a leftmost black cell. In the five columns beginning there, one site starts both
  repeats by `2T + 113`; for `T ≥ 1` one site finishes `011` and `100` by `4T + 126`, and one finishes all four
  triples by `8T + 258`; displaced bands have deadlines depending only on `T` and the displacement.
* `white_run_le_evol`: a white run starting on or inside the moving left edge is at most two longer than its
  distance from that edge.
* `all_pairs_on_flanks`, `no_period_two_of_east_split`: under an eventually alternating centre, sites `-3`, `-2`
  and `1` each read all four pairs cofinally; `10` and `11` starting at `1` arbitrarily late on one tick parity
  exclude eventual period two.

The proofs are in `Rule30Certificates/TemporalPairs…`: six strip certificates for 31 of the 32 assignments of avoided
repeat colours, the interior clock of the last (`TemporalPairsCore`, periods 5 and 9), the run windows, and the
13-cell control game with its diagonal argument (`TemporalPairsForks`, `TemporalPairsControl`). Each theorem here
restates the support module's theorem of the same name.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

section
open Rule30Jen Rule30Realization
open GenericStrip RepeatBand DoubletCertificate DoubletTables
open FiveColumnDichotomy
/-- Only the three indicated pairs and a single lag need to be excluded
for complete cofinal vocabulary, even on unrestricted whole-line rows. -/
theorem five_or_lag (x : Int → Bool) (i : Int) : (∃ j : Fin 5, ∀ a b, CofinalPair (evol x) (i+j.val) a b) ∨ ∃ k : Fin 3, PairLag x (i+k.val) 45 :=
  FiveColumnDichotomy.five_or_lag x i
end

section
open Rule30Jen Rule30Realization
open RepeatBand
open FourColumnBoundary
/-- Every prescribed eastern tail extends to a row with black cells
arbitrarily far west, no eventually periodic column, and a permanent
missing repeat at each of sites zero through three. -/
theorem aperiodic_control (R : Int → Bool) : ∃ x : Int → Bool, (∀ j, 5≤j → x j=R j) ∧ AvoidsMask (evol x) 4 0 9 0 ∧ (∀ i : Int, ¬∃ a p : Nat, 0<p ∧ ∀ t, a≤t → evol x (t+p) i=evol x t i) ∧ ∀ L : Int, ∃ j, j<L ∧ x j=true :=
  FourColumnBoundary.aperiodic_control R
end

section
open Rule30Jen Rule30Realization
open RepeatBand RunStarts
open FiveColumnRunWindows
/-- Four length-three words and all four pairs recur at one fixed site. -/
theorem pairs_and_run_ends {x : Int → Bool} {lo : Int} (edge : x lo=true) (white : ∀ j : Int, j<lo → x j=false) (i : Int) : ∃ j : Fin 5, (∀ a b, CofinalPair (evol x) (i+j.val) a b) ∧ ∀ b, CofinalTriple (evol x) (i+j.val) (!b) b b ∧ CofinalTriple (evol x) (i+j.val) b b (!b) :=
  FiveColumnRunWindows.pairs_and_run_ends edge white i
end

section
open Rule30Jen Rule30Realization
open RepeatBand RunStarts
open FiveColumnRunWindows
theorem repeats_at_left_edge {x : Int → Bool} {lo : Int} (edge : x lo=true) (white : ∀ j : Int, j<lo → x j=false) (T : Nat) : ∃ j : Fin 5, ∀ b : Bool, ∃ t, T≤t ∧ t≤2*T+113 ∧ evol x t (lo+j.val)=b ∧ evol x (t+1) (lo+j.val)=b :=
  FiveColumnRunWindows.repeats_at_left_edge edge white T
end

section
open Rule30Jen Rule30Realization
open RepeatBand RunStarts
open FiveColumnRunWindows
theorem onsets_at_left_edge {x : Int → Bool} {lo : Int} (edge : x lo=true) (white : ∀ j : Int, j<lo → x j=false) (T : Nat) (h : 1≤T) : ∃ j : Fin 5, ∀ b : Bool, ∃ t, T≤t ∧ t+2≤4*T+126 ∧ evol x t (lo+j.val)=(!b) ∧ evol x (t+1) (lo+j.val)=b ∧ evol x (t+2) (lo+j.val)=b :=
  FiveColumnRunWindows.onsets_at_left_edge edge white T h
end

section
open Rule30Jen Rule30Realization
open RepeatBand RunStarts
open FiveColumnRunWindows
theorem all_four_by {x : Int → Bool} {lo : Int} (edge : x lo=true) (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) : ∃ j : Fin 5, ∀ a b : Bool, ∃ t, T≤t ∧ t+1≤deadline (i-lo) T ∧ evol x t (i+j.val)=a ∧ evol x (t+1) (i+j.val)=b :=
  FiveColumnRunWindows.all_four_by edge white i T
end

section
open Rule30Jen Rule30Realization
open RepeatBand RunStarts
open FiveColumnRunWindows
/-- All four boundary triples of the two run colours in one window at the
same site. A triple is counted through its final reading. -/
theorem four_triples_by {x : Int → Bool} {lo : Int} (edge : x lo=true) (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) : ∃ j : Fin 5, ∀ b : Bool, ∀ entering : Bool, ∃ t, T≤t ∧ t+2≤bothBy (i-lo) (deadline (i-lo) T) ∧ evol x t (i+j.val)=(if entering then !b else b) ∧ evol x (t+1) (i+j.val)=b ∧ evol x (t+2) (i+j.val)=(if entering then b else !b) :=
  FiveColumnRunWindows.four_triples_by edge white i T
end

section
open Rule30Jen Rule30Realization
open RepeatBand RunStarts
open FiveColumnRunWindows
theorem four_triples_at_left_edge {x : Int → Bool} {lo : Int} (edge : x lo=true) (white : ∀ j : Int, j<lo → x j=false) (T : Nat) (h : 1≤T) : ∃ j : Fin 5, ∀ b : Bool, ∀ entering : Bool, ∃ t, T≤t ∧ t+2≤8*T+258 ∧ evol x t (lo+j.val)=(if entering then !b else b) ∧ evol x (t+1) (lo+j.val)=b ∧ evol x (t+2) (lo+j.val)=(if entering then b else !b) :=
  FiveColumnRunWindows.four_triples_at_left_edge edge white T h
end

section
open Rule30Jen Rule30Realization Rule30CenterRuns
open RunStarts
/-- A white run has length at most the distance to the moving left edge
plus two, including time zero and arbitrary eastern tails. -/
theorem white_run_le_evol {x : Int → Bool} {lo : Int} (edge : x lo=true) (white : ∀ j : Int, j<lo → x j=false) (i : Int) (a L : Nat) (inside : lo-(a:Int)≤i) (run : ∀ t, a≤t → t<a+L → evol x t i=false) : L ≤ (i-lo+(a:Int)).toNat+2 :=
  RunStarts.white_run_le_evol edge white i a L inside run
end

section
open Rule30Jen Rule30PeriodTwo Rule30Realization
open RepeatBand
open AlternatingFlanks
/-- Sites −2 and −3 exhibit doubled free bits on opposite alignments, while
site +1 exhibits the consecutive doubles in 00110. -/
theorem all_pairs_on_flanks {T : Nat} (clock : Clock T) : (∀ a b, CofinalPair cell (-3) a b) ∧ (∀ a b, CofinalPair cell (-2) a b) ∧ (∀ a b, CofinalPair cell 1 a b) :=
  AlternatingFlanks.all_pairs_on_flanks clock
end

section
open Rule30Jen Rule30PeriodTwo Rule30Realization
open RepeatBand
open AlternatingFlanks
/-- If 10 and 11 both start arbitrarily late at +1 on the SAME absolute
parity, the two readings force opposite centre colours on that parity. -/
theorem no_period_two_of_east_split (p : Fin 2) (split : ∀ b : Bool, ∀ B, ∃ t, B≤t ∧ t%2=p.val ∧ cell t 1=true ∧ cell (t+1) 1=b) : ¬∃ T, ∀ t, T≤t → cell (t+2) 0=cell t 0 :=
  AlternatingFlanks.no_period_two_of_east_split p split
end

end Ruliology.CellularAutomata.Rule30TemporalPairs
