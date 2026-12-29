module

public import Ruliology.CellularAutomata.Rule30PrescribedDiagonals
public import Ruliology.CellularAutomata.Rule30UndisturbedStarts

/-!
# Almost every word is never repeated in an undisturbed pattern

White diagonals begin again and again on every column of an undisturbed start (`white_again`, from `Rule30UndisturbedStarts.forks`). So a word
that is repeated in one of its columns stands beside white diagonals of every length (`settles_carries`), and
`Rule30PrescribedDiagonals.few_words` applies.

* `few_settle`: the bound for the words of length `P` that are repeated in some column of some undisturbed start.
* `almost_every_word`: for every `m`, from some length on fewer than one word in `m` is among them.

`Rule30UndisturbedStarts.almost_every_start` is about almost every start and all words; this is about all starts and almost every word.
Whether an undisturbed start has an eventually periodic column is open. The single black cell is not an undisturbed start.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30UndisturbedWords

open Rule30Realization (evol)
open Rule30PrescribedDiagonals (Carries never_repeats few_words share)
open Rule30UndisturbedStarts (Undisturbed undisturbed_iff evol_start forks start strip White)

/-- On every column of an undisturbed start all-white left diagonals begin again and again. -/
theorem white_again {x : Int → Bool} (u : Undisturbed x) (i : Int) (T : Nat) :
    ∃ t, T ≤ t ∧ ∀ k : Nat, evol x (t+k) (i-(k:Int)) = false := by
  obtain ⟨c, rfl⟩ := (undisturbed_iff x).mp u
  obtain ⟨d, hd, white⟩ := forks c (T + i.toNat)
  have hi : i ≤ i.toNat := Int.self_le_toNat i
  refine ⟨((d:Int)+1-i).toNat, by omega, fun k => ?_⟩
  rw [evol_start]
  have e : ((((d:Int)+1-i).toNat + k : Nat) : Int) + (i-(k:Int)) = ((d+1:Nat):Int) := by omega
  rw [e, ite_eq_right (by omega), Int.toNat_natCast]
  exact white _

/-- Some column of some undisturbed start repeats `w` from some tick on. -/
def Settles (w : List Bool) : Prop :=
  ∃ x, Undisturbed x ∧ ∃ (i : Int) (T : Nat), ∀ n, evol x (T+n) i = w.getD (n % w.length) false

/-- Such a word stands beside white diagonals of every length. -/
theorem settles_carries {w : List Bool} (s : Settles w) (j : Nat) : Carries (fun _ => false) j w := by
  obtain ⟨x, u, i, T, rep⟩ := s
  refine Classical.byContradiction fun typical => ?_
  exact never_repeats typical (fun T => (white_again u i T).imp fun t h => ⟨h.1, fun k _ => h.2 k⟩) T rep

/-- **Almost every word is never repeated in an undisturbed pattern.** At most `(50/27) · (94/25)^j · P · 2^(P-2j-1)` of the `2^P`
words of length `P ≥ 2 j + 1` are repeated, from some tick on, by some column of some undisturbed start. -/
theorem few_settle {j P : Nat} (long : 2*j+1 ≤ P) {l : List (List Bool)} (nd : l.Nodup) (all : ∀ w ∈ l, w.length = P ∧ Settles w) :
    27 * 25^j * l.length ≤ 50 * 94^j * (P * 2^(P-(2*j+1))) :=
  few_words _ long nd fun w hw => ⟨(all w hw).1, settles_carries (all w hw).2 j⟩

/-- **Almost every word.** For every `m`, from some length on, fewer than one in `m` of the words of length `P` is ever repeated in a
column of some undisturbed start. -/
theorem almost_every_word (m : Nat) : ∃ P₀, ∀ P, P₀ ≤ P →
    ∀ l : List (List Bool), l.Nodup → (∀ w ∈ l, w.length = P ∧ Settles w) → m * l.length < 2^P := by
  obtain ⟨P₀, h⟩ := share m
  exact ⟨P₀+1, fun P hP l nd all => h P (by omega) _ (few_settle (by omega) nd all)⟩

end Ruliology.CellularAutomata.Rule30UndisturbedWords
