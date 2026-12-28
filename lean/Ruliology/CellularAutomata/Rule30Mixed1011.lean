module
public import Ruliology.CellularAutomata.Rule30Mixed1011EdgeSeven
public import Ruliology.CellularAutomata.Rule30Mixed1011EdgeEight
public import Ruliology.CellularAutomata.Rule30Mixed1011Mixed
/-!
# Mixed periodic words ending in 1011

For every column of a row with a leftmost black cell, no nonempty list
of Piece words can repeat forever. Six-cell strip certificates compose
under concatenation. A finite rank argument handles the exceptional
seven-zero word and separately the eight-zero word. The mismatch
theorem gives explicit finite deadlines for all single gaps of length ≥ 7.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Mixed1011
open Rule30EdgeRank Rule30Realization Rule30Mixed1011 Rule30FiniteStrips
variable {X : Int → Bool} {L : Int} (hb : X L = true) (hw : ∀ i, i<L → X i=false) (J : Int)
include hb hw
def pattern (q : Nat) := List.replicate q false ++ [true,false,true,true]
def offset (i lo : Int) (q T : Nat) :=
  if q = 7 then 3*T+156+3*(i-lo).toNat else if q = 8 then 7*T+1362+7*(i-lo).toNat else T+11*(q+4)+distance i lo

omit hb hw in
theorem digit (q j : Nat) (hj : j < q+4) :
    (pattern q).getD j false = (j==q || j==q+2 || j==q+3) := by
  unfold pattern
  rw [List.getD_eq_getElem?_getD]
  by_cases e : j<q
  · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate]
    simp [e,show j ≠ q by omega,show j ≠ q+2 by omega,show j ≠ q+3 by omega]
  · rw [List.getElem?_append_right (by simp;omega)]
    rw [List.length_replicate]
    have cases' : j=q ∨ j=q+1 ∨ j=q+2 ∨ j=q+3 := by omega
    rcases cases' with rfl|rfl|rfl|rfl <;> simp

theorem mismatch (q T : Nat) (hq : 7 ≤ q) :
    ∃ d, d ≤ offset J L q T ∧ evol X (T+d) J ≠ (pattern q).getD (d%(q+4)) false := by
  apply Classical.byContradiction
  intro hn
  have h (d : Nat) (hd : d ≤ offset J L q T) :
      evol X (T+d) J = (pattern q).getD (d%(q+4)) false :=
    Classical.byContradiction fun ne => hn ⟨d,hd,ne⟩
  by_cases e : q=7
  · subst q
    apply improved_bound X J hb hw T
    intro d hd
    rw [h d hd,digit _ _ (Nat.mod_lt _ (by decide))]
    rfl
  by_cases f : q=8
  · subst q
    apply eight_bound X J hb hw T
    intro d hd
    rw [h d hd,digit _ _ (Nat.mod_lt _ (by decide))]
    rfl
  obtain ⟨d,hd,ne⟩ := mixed_deadline [.longGap (q-9)] rfl hb hw J T
  have eq : wordOf [.longGap (q-9)] = pattern q := by
    simp [wordOf,Piece.word,Z,suffix,pattern,show q-9+9=q by omega]
  rw [eq,show (pattern q).length = q+4 by simp [pattern]] at hd ne
  exact ne (h d (by simpa [offset,e,f] using hd))

theorem no_single (q : Nat) (hq : 7 ≤ q) : ¬ EventuallyWord X J (pattern q) := by
  rintro ⟨T,h⟩
  obtain ⟨d,_,ne⟩ := mismatch hb hw J q T hq
  exact ne (by simpa [pattern] using h (T+d) (by omega))

omit hb hw in
theorem weak (ps : List Piece) (h : ps.any Piece.strong = false) :
    11 ∣ (wordOf ps).length ∧ ∀ j, j < (wordOf ps).length →
      (wordOf ps).getD j false = (pattern 7).getD (j%11) false := by
  induction ps with
  | nil => simp [wordOf]
  | cons p ps ih =>
    simp only [List.any_cons,Bool.or_eq_false_iff] at h
    have ep : p = .seven := by cases p <;> first | rfl | exact absurd h.1 (by simp [Piece.strong])
    subst p
    obtain ⟨div,eq⟩ := ih h.2
    change 11 ∣ (pattern 7 ++ wordOf ps).length ∧ ∀ j, j < (pattern 7 ++ wordOf ps).length →
      (pattern 7 ++ wordOf ps).getD j false = _
    have len : (pattern 7).length = 11 := rfl
    rw [List.length_append,len]
    refine ⟨by omega, ?_⟩
    intro j hj
    rw [List.getD_eq_getElem?_getD]
    by_cases sm : j < 11
    · rw [List.getElem?_append_left (by omega),Nat.mod_eq_of_lt sm,List.getD_eq_getElem?_getD]
    · rw [List.getElem?_append_right (by omega),len,← List.getD_eq_getElem?_getD,
          eq _ (by omega),show (j-11)%11=j%11 by omega]

/-- Every nonempty concatenation, including powers of the weak word. -/
theorem no_mixture (ps : List Piece) (hne : ps ≠ []) :
    ¬ EventuallyWord X J (wordOf ps) := by
  cases hs : ps.any Piece.strong with
  | true =>
    have c := chain ps hne
    rw [hs] at c
    exact exclude c hb hw J
  | false =>
    obtain ⟨div,eq⟩ := weak ps hs
    have pos : 0 < (wordOf ps).length := by
      cases ps with
      | nil => contradiction
      | cons p ps => cases p <;> simp [wordOf,Piece.word,Z,O,suffix] <;> omega
    rintro ⟨T,h⟩
    apply no_single hb hw J 7 (by decide)
    refine ⟨T,fun t ht => ?_⟩
    rw [h t ht,eq _ (Nat.mod_lt _ pos),Nat.mod_mod_of_dvd _ div]
    rfl
end Ruliology.CellularAutomata.Rule30Mixed1011
