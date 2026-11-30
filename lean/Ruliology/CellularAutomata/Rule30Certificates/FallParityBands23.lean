module

public import Ruliology.CellularAutomata.Rule30Certificates.FallParityBandsWalk
public import Ruliology.CellularAutomata.Rule30Certificates.FallParityBandsEastData
import all Ruliology.CellularAutomata.Rule30Certificates.FallParityData

/-! Evolving the eastern boundary of a fall calendar. Built on `Rule30FallParities`,
KDRonald3 and Claude's strip method, and Jen. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FallParities

open Rule30FallResidues Rule30StripCertificates

def calendar16 (last : Nat) : List Nat := [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,last]

theorem no_calendar16 {s : Nat} (i : Int) (b : Fin 2) :
    ¬ Run 16 2 (fun j => (calendar16 b.val).getD j 0) (fun t => rowW 16 (s+t) i) := by
  intro run
  have bound := b.isLt
  rcases (show b.val=0 ∨ b.val=1 by omega) with h | h
  · rw [h] at run
    exact no_padded_calendar i run physical16_zero
  · rw [h] at run
    exact no_padded_calendar i run physical16_one

private theorem physical_slice {v w k : Nat} (hw : k+v≤w) (t : Nat) (i : Int) :
    slice v k (rowW w t i) = rowW v t (i+k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<v
  · rw [slice_bit hj, rowW_bit _ _ _ _ (by omega), rowW_bit _ _ _ _ hj]
    congr 1
    omega
  · have a := Nat.lt_of_lt_of_le (Nat.mod_lt ((rowW w t i) >>> k) (Nat.two_pow_pos v))
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : v≤j))
    have b := Nat.lt_of_lt_of_le (rowW_lt v t (i+k))
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : v≤j))
    exact (Nat.testBit_lt_two_pow a).trans (Nat.testBit_lt_two_pow b).symm

private theorem contains_calendar16 : ∀ l ∈ residual23, ∃ (k : Fin 8) (b : Fin 2),
    ∀ j : Fin 16, l.getD (k.val+j.val) 0 = (calendar16 b.val).getD j.val 0 := by
  intro l hl
  simp only [residual23, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- The only normalized 22-site calendar still possible on the singleton. -/
def last22 : List Nat := [0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]

theorem unique_22_calendar (i : Int)
    (none : ∀ j : Fin 22, ¬ (Cofinal (i+j.val) (0 : Fin 2) ∧ Cofinal (i+j.val) (1 : Fin 2))) :
    ∃ s, Run 22 2 (fun j => last22.getD j 0) (fun t => rowW 22 (s+t) i) := by
  obtain ⟨s,a,valid,zero,run⟩ := physical_calendar (by decide : 0<22) i none
  rcases cls22 a valid zero with good | listed
  · exact (no_physical_pair _ _ _ (good _ run)).elim
  have alternatives : ∀ l ∈ two22, l=last22 ∨ ∃ (k : Fin 7) (b : Fin 2),
      ∀ j : Fin 16, l.getD (k.val+j.val) 0 = (calendar16 b.val).getD j.val 0 := by
    intro l hl
    simp only [two22,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have full := run_congr (b:=fun j => (labelsOf 22 a).getD j 0)
    (fun _ hj => (labelsOf_getD hj).symm) run
  rcases alternatives _ listed with eq | ⟨k,b,hit⟩
  · exact ⟨s,eq ▸ full⟩
  · have hk : k.val+16≤22 := by have := k.isLt; omega
    have short := slice_run hk full
    simp only [physical_slice hk] at short
    exact (no_calendar16 (i+k.val) b (run_congr (fun j hj => hit ⟨j,hj⟩) short)).elim

/-- Every 23 consecutive singleton columns contain a fixed site with
black-to-white transitions cofinally often on both clock parities. -/
theorem two_parities_every_23 (i : Int) :
    ∃ j : Fin 23, Cofinal (i+j.val) (0 : Fin 2) ∧ Cofinal (i+j.val) (1 : Fin 2) := by
  apply parity23_of_residual _ i
  intro l hl s u run
  obtain ⟨k,b,hit⟩ := contains_calendar16 l hl
  have hk : k.val+16≤23 := by have := k.isLt; omega
  have short := slice_run hk run
  simp only [physical_slice hk] at short
  exact no_calendar16 (u+k.val) b (run_congr (fun j hj => hit ⟨j,hj⟩) short)

theorem run_of_physical_falls (w s : Nat) (i : Int) (a : Nat → Nat)
    (phase : ∀ j, j<w → ∀ t, Fall (i+j) (s+t) → t%2=a j) :
    Run w 2 a (fun t => rowW w (s+t) i) := by
  refine ⟨fun _ => rowW_lt _ _ _, fun t => ⟨physical_successor _ _ _ _,(fits_iff _ _ _).mpr ?_⟩⟩
  intro j on off
  by_cases hj : j<w
  · rw [rowW_bit _ _ _ _ hj] at on off
    exact (permit_bit ..).trans (decide_eq_true ⟨hj,(phase j hj t ⟨on,by simpa [Nat.add_assoc] using off⟩).symm⟩)
  · have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rowW_lt w (s+t) i)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w≤j)))
    simp [z] at on

/-- Relative localization. If fourteen columns eventually fall only on
one phase and the column between the two groups of seven only on the
opposite phase, the next column to the east falls on both phases cofinally. -/
theorem east_of_seven_one_seven (i : Int) (p : Fin 2) (T : Nat)
    (calendar : ∀ j : Fin 15, ∀ t, T ≤ t → Fall (i+j.val) t →
      t%2 = if j.val=7 then 1-p.val else p.val) :
    Cofinal (i+15) (0 : Fin 2) ∧ Cofinal (i+15) (1 : Fin 2) := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨a,B,late⟩ := late_single_parity absent
  let s := 2*(T+B)+p.val
  let b : Fin 2 := ⟨(a.val+p.val)%2, by omega⟩
  apply no_calendar16 (s:=s) i b
  apply run_of_physical_falls
  intro j hj t fall
  have tab : ∀ r : Fin 2, ∀ h : Fin 16, (calendar16 r.val).getD h.val 0 =
      (if h.val=15 then r.val else if h.val=7 then 1 else 0) := by decide +kernel
  rw [tab b ⟨j,hj⟩]
  have hp := p.isLt
  have ha := a.isLt
  by_cases he : j=15
  · subst j
    have ab := late (s+t) (by dsimp [s]; omega) (by simpa using fall)
    change t%2=(a.val+p.val)%2
    dsimp [s] at ab
    omega
  · have c := calendar ⟨j,by omega⟩ (s+t) (by dsimp [s]; omega) fall
    dsimp [s] at c
    simp only [ite_eq_right he]
    split <;> split at c <;> omega

end Ruliology.CellularAutomata.Rule30FallParities
