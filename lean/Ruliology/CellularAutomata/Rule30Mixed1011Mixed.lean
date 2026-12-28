module
public import Ruliology.CellularAutomata.Rule30Certificates.Mixed1011MixedData
public import Ruliology.CellularAutomata.Rule30Mixed1011MixedDeadline
/-! A freely concatenated grammar. Each piece has its own independent parameters.
Z n is n zeros and O n is n ones. The order is chronological. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Mixed1011
open Rule30Realization Rule30FiniteStrips
def Z (n : Nat) : Word := List.replicate n false
def O (n : Nat) : Word := List.replicate n true
def suffix : Word := [true,false,true,true]
inductive Piece where
  | seven
  | longGap (n : Nat)
  | twoSeven
  | twoLong (n : Nat)
  | manySeven (m : Nat)
  | manyLong (m n : Nat)
  | bridgeSix (m : Nat)
  | bridgeEight (m : Nat)
  | bridgeLong (m n : Nat)

def Piece.word : Piece → Word
  | .seven => Z 7 ++ suffix
  | .longGap n => Z (n+9) ++ suffix
  | .twoSeven => O 2 ++ Z 7 ++ suffix
  | .twoLong n => O 2 ++ Z (n+9) ++ suffix
  | .manySeven m => O (m+6) ++ Z 7 ++ suffix
  | .manyLong m n => O (m+6) ++ Z (n+9) ++ suffix
  | .bridgeSix m => Z (m+11) ++ O 2 ++ Z 6 ++ suffix
  | .bridgeEight m => Z (m+9) ++ O 2 ++ Z 8 ++ suffix
  | .bridgeLong m n => Z (m+9) ++ O 2 ++ Z (n+9) ++ suffix

def Piece.strong : Piece → Bool
  | .seven => false
  | _ => true

theorem singletonCopies (c : Bool) (n : Nat) :
    copies [c] n = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies,ih,List.replicate_succ]

theorem selected (i : Fin 9) (m n : Nat) :
    Contracts (catalog[i.val]'i.isLt).strong (expand (catalog[i.val]'i.isLt) m n) :=
  valid_contracts _ (List.all_eq_true.mp catalog_valid _ (List.getElem_mem i.isLt)) m n

theorem repeatPrefix (n k : Nat) (b : Bool) :
    List.replicate (n+k) b = List.replicate k b ++ List.replicate n b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,List.replicate_succ,ih,List.replicate_succ]
    rfl

theorem Piece.sound (b : Piece) : Contracts b.strong b.word := by
  cases b with
  | seven => exact selected 0 0 0
  | longGap n =>
    have e := selected 1 0 n
    unfold expand at e
    change Contracts true (([] ++ [] ++ Z 9 ++ copies [false] n) ++ suffix) at e
    rw [singletonCopies] at e
    exact e
  | twoSeven => exact selected 2 0 0
  | twoLong n =>
    have e := selected 3 0 n
    change Contracts true ((O 2 ++ [] ++ Z 9 ++ copies [false] n) ++ suffix) at e
    rw [singletonCopies] at e
    exact e
  | manySeven m =>
    have e := selected 4 m 0
    change Contracts true ((O 6 ++ copies [true] m ++ Z 7 ++ []) ++ suffix) at e
    rw [singletonCopies,List.append_nil] at e
    exact e
  | manyLong m n =>
    have e := selected 5 m n
    change Contracts true ((O 6 ++ copies [true] m ++ Z 9 ++ copies [false] n) ++ suffix) at e
    rw [singletonCopies,singletonCopies] at e
    simp only [Piece.word,Piece.strong,Z,O]
    rw [repeatPrefix m 6 true, repeatPrefix n 9 false]
    simpa only [Z,O,List.append_assoc] using e
  | bridgeSix m =>
    have e := selected 6 m 0
    change Contracts true ((Z 11 ++ copies [false] m ++ (O 2 ++ Z 6) ++ []) ++ suffix) at e
    rw [singletonCopies,List.append_nil] at e
    simp only [Piece.word,Piece.strong,Z,O]
    rw [repeatPrefix m 11 false]
    simpa only [Z,O,List.append_assoc] using e
  | bridgeEight m =>
    have e := selected 7 m 0
    change Contracts true ((Z 9 ++ copies [false] m ++ (O 2 ++ Z 8) ++ []) ++ suffix) at e
    rw [singletonCopies,List.append_nil] at e
    simp only [Piece.word,Piece.strong,Z,O]
    rw [repeatPrefix m 9 false]
    simpa only [Z,O,List.append_assoc] using e
  | bridgeLong m n =>
    have e := selected 8 m n
    change Contracts true ((Z 9 ++ copies [false] m ++ (O 2 ++ Z 9) ++ copies [false] n) ++ suffix) at e
    rw [singletonCopies,singletonCopies] at e
    simp only [Piece.word,Piece.strong,Z,O]
    rw [repeatPrefix m 9 false, repeatPrefix n 9 false]
    simpa only [Z,O,List.append_assoc] using e

def wordOf (ps : List Piece) := ps.flatMap Piece.word
theorem chain (ps : List Piece) (hne : ps ≠ []) :
    Contracts (ps.any Piece.strong) (wordOf ps) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    by_cases h : ps = []
    · subst ps;simpa [wordOf] using p.sound
    · simpa [wordOf] using p.sound.join (ih h)

theorem mixed_deadline (ps : List Piece) (hs : ps.any Piece.strong = true)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hz : ∀ j, j < lo → x j = false)
    (i : Int) (T : Nat) :
    ∃ d, d ≤ T + 11*(wordOf ps).length + distance i lo ∧
      evol x (T+d) i ≠ (wordOf ps).getD (d % (wordOf ps).length) false := by
  have hc := chain ps (by intro e;subst ps;contradiction)
  rw [hs] at hc
  exact contract_deadline hc hlo hz i T
end Ruliology.CellularAutomata.Rule30Mixed1011
