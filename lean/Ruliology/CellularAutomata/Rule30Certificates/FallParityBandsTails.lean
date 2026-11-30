module

public import Ruliology.CellularAutomata.Rule30Certificates.FallParityBands23
public import Ruliology.CellularAutomata.Rule30Certificates.FallParityBandsHoleData
import all Ruliology.CellularAutomata.Rule30Certificates.FallParityData

/-! A single site with unrestricted falls separates two normalized flank
calendars. A physical tail cannot contain any certified local obstruction. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FallParities
open Rule30FallResidues Rule30StripCertificates

abbrev BothFalls (i : Int) := Cofinal i (0 : Fin 2) ∧ Cofinal i (1 : Fin 2)

/-- Labels 0 and 1 prescribe the absolute time parity. Label 2 is free. -/
def Tail (i : Int) (l : List Nat) : Prop :=
  ∃ T, ∀ j, j<l.length → ∀ t, T≤t → Fall (i+j) t →
    l.getD j 0 = 2 ∨ l.getD j 0 = t%2

private theorem spin_get (p : Fin 2) {l : List Nat} {j : Nat} (hj : j<l.length) :
    (spinWord p l).getD j 0 = if l.getD j 0 = 2 then 2 else (l.getD j 0+p.val)%2 := by
  simp [spinWord,spinNat,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]

theorem append_tail {i : Int} {l r : List Nat} (hl : Tail i l)
    (hr : Tail (i+l.length) r) : Tail i (l++r) := by
  obtain ⟨A,ha⟩ := hl
  obtain ⟨B,hb⟩ := hr
  refine ⟨A+B, fun j hj t ht hit => ?_⟩
  by_cases h : j<l.length
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left h] using ha j h t (by omega) hit
  · have hlr := List.length_append (as:=l) (bs:=r)
    have e : i+l.length+((j-l.length : Nat) : Int)=i+j := by omega
    have part := hb (j-l.length) (by omega) t (by omega) (e ▸ hit)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : l.length≤j)] using part

theorem tail_part {l w : List Nat} {k : Nat} {i : Int} (h : Tail i l)
    (bound : k+w.length≤l.length) (same : ∀ j, j<w.length → l.getD (k+j) 0=w.getD j 0) :
    Tail (i+k) w := by
  obtain ⟨T,ht⟩ := h
  refine ⟨T,fun j hj t late hit => ?_⟩
  rw [←same _ hj]
  apply ht _ (by omega) _ late
  simpa [Int.add_assoc] using hit

theorem avoid_cover (w : List Nat) (hw : w∈coverWords) (p : Fin 2) (i : Int) :
    ¬ Tail i (spinWord p w) := by
  rintro ⟨T,ht⟩
  let s := 2*T+p.val
  have phase (j : Nat) (hj : j<w.length) (t : Nat) (hit : Fall (i+j) (s+t)) :
      w.getD j 0 = 2 ∨ w.getD j 0 % 2 = t%2 := by
    have a := ht j (by simpa [spinWord,spinNat] using hj) (s+t) (by dsimp [s]; omega) hit
    rw [spin_get p hj] at a
    by_cases f : w.getD j 0=2
    · exact Or.inl f
    · simp only [ite_eq_right f] at a
      right
      dsimp [s] at a
      omega
  have labels : ∀ u ∈ coverWords, ∀ j : Fin u.length, u.getD j.val 0 ≤ 2 := by decide +kernel
  have actual (j : Nat) (hj : j<w.length) (t : Nat) (hit : Fall (i+j) (s+t)) :
      w.getD j 0 = 2 ∨ w.getD j 0 = t%2 := by
    have bound : w.getD j 0 ≤ 2 := labels _ hw ⟨j,hj⟩
    rcases phase j hj t hit with h | h <;> omega
  simp only [coverWords, List.mem_cons] at hw
  rcases hw with rfl | rfl | hole
  · apply no_calendar16 (s:=s) i 0
    apply run_of_physical_falls
    intro j hj t hit
    obtain hh | hh := actual j hj t hit
    · have bits : ∀ j : Fin 16, (calendar16 0).getD j.val 0 < 2 := by decide +kernel
      exact False.elim ((Nat.ne_of_lt (bits ⟨j,hj⟩)) hh)
    · exact hh.symm
  · apply no_calendar16 (s:=s) i 1
    apply run_of_physical_falls
    intro j hj t hit
    obtain hh | hh := actual j hj t hit
    · have bits : ∀ j : Fin 16, (calendar16 1).getD j.val 0 < 2 := by decide +kernel
      exact False.elim ((Nat.ne_of_lt (bits ⟨j,hj⟩)) hh)
    · exact hh.symm
  · apply no_physical_pair w.length s i
    apply all_holeWords w hole _ (fun _ => rowW_lt _ _ _)
    intro t
    refine ⟨physical_successor _ _ _ _,(fits_iff _ _ _).mpr ?_⟩
    intro j on off
    by_cases hj : j<w.length
    · rw [rowW_bit _ _ _ _ hj] at on off
      rw [wordMask_bit, decide_eq_true_eq]
      exact ⟨hj,(actual j hj t ⟨on,by simpa [Nat.add_assoc] using off⟩).symm⟩
    · have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rowW_lt w.length (s+t) i)
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w.length≤j)))
      simp [z] at on

theorem tail_of_classifies {w : Nat} {menu : List (List Nat)} (pos : 0<w)
    (classes : ClassifiesAny w 2 menu) (i : Int)
    (none : ∀ j : Fin w, ¬ BothFalls (i+j.val)) :
    ∃ l ∈ menu, ∃ p : Fin 2, l.length=w ∧ Tail i (spinWord p l) := by
  obtain ⟨s,a,valid,zero,run⟩ := physical_calendar pos i none
  rcases classes a valid zero with good | listed
  · exact (no_physical_pair _ _ _ (good _ run)).elim
  let p : Fin 2 := ⟨s%2,by omega⟩
  refine ⟨_,listed,p,by simp [labelsOf],s,?_⟩
  intro j hj t ht hf
  have hjw : j<w := by simpa [spinWord,spinNat,labelsOf] using hj
  have e := (fits_iff _ _ _).mp (run.edge (t-s)).2 j
  have h := hf.1
  have h' := hf.2
  simp only [rowW_bit _ _ _ _ hjw,show s+(t-s)=t by omega,show s+(t-s+1)=t+1 by omega] at e
  have ph := e h h'
  rw [permit_bit,decide_eq_true_eq] at ph
  have aj := ph.2
  have small := valid j hjw
  right
  rw [spin_get p (by simpa [labelsOf]),labelsOf_getD hjw]
  change (if a j=2 then 2 else (a j+s%2)%2)=t%2
  simp only [ite_eq_right (by omega : a j≠2)]
  omega

end Ruliology.CellularAutomata.Rule30FallParities
