module

public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsSix
public import Ruliology.CellularAutomata.Rule30Certificates.TemporalPairsDeadline

/-! A common finite interval forces both repeat colours at one of six sites.
The site may depend on the onset of the interval. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace DoubletBand

open Rule30Jen Rule30Realization
open GenericStrip DoubletCertificate DoubletTables

theorem table_bounds : ∀ h : Fin 6,
    3≤(cert h).constrained ∧ (cert h).pairs.length≤5 ∧
    ∀ r : Fin (2^(cert h).width), (cert h).height r.val≤5 := by decide +kernel

theorem mask_for {w : Nat} (f : Fin w → Bool) :
    ∃ mask : Fin (2^w), ∀ j : Fin w, mask.val.testBit j.val = f j := by
  let bits (i : Int) := if h : i.toNat<w then f ⟨i.toNat,h⟩ else false
  refine ⟨row bits w 0 0,fun j => ?_⟩
  have small : (j.val : Int)<w := by have := j.isLt; omega
  simpa [bits,evol,j.isLt,small] using row_bit bits w 0 0 j.val j.isLt

/-- A shared deadline for every mask on six sites. The maximum possible offset
of its constrained subword is three. -/
def bandDeadline (i : Int) (T : Nat) : Nat := cutoff T (i.natAbs+3) 5 6

theorem bandDeadline_formula (i : Int) (T : Nat) :
    bandDeadline i T = 64*T+127*(i.natAbs+3)+756 := by
  simp only [bandDeadline,cutoff]
  omega

/-- The six short certificates may supply any common endpoint E. Their spatial
cover then gives both repeated colours within that interval at one site. -/
theorem both_colours_before_of_history_mask_hits (f : Nat → Int → Bool) (i : Int) (T E : Nat)
    (hit : ∀ (k h : Fin 6), k.val+(cert h).constrained ≤ 6 →
      ∃ (t : Nat) (j : Fin (cert h).constrained), T≤t ∧ t<E ∧
        f t (i+k.val+j.val)=(cert h).mask.testBit j.val ∧
        f (t+1) (i+k.val+j.val)=(cert h).mask.testBit j.val) : ∃ j : Fin 6,
    ∀ b : Bool, ∃ t, T≤t ∧ t<E ∧ f t (i+j.val)=b ∧ f (t+1) (i+j.val)=b := by
  classical
  apply Classical.byContradiction
  intro none
  have misses (j : Fin 6) : ∃ b : Bool, ¬∃ t, T≤t ∧ t<E ∧
      f t (i+j.val)=b ∧ f (t+1) (i+j.val)=b :=
    Classical.not_forall.mp (fun atJ => none ⟨j,atJ⟩)
  let colour (j : Fin 6) := Classical.choose (misses j)
  obtain ⟨m, bits⟩ := mask_for colour
  obtain ⟨k, h, room, sub⟩ := covers_six m
  obtain ⟨t,j,lo,hi,a,b⟩ := hit k h room
  let site : Fin 6 := ⟨k.val+j.val,by have := j.isLt; omega⟩
  have wanted : (cert h).mask.testBit j.val=colour site := (sub j).symm.trans (bits site)
  have pos : i+k.val+j.val = i+site.val := by dsimp [site]; omega
  rw [pos,wanted] at a b
  exact (Classical.choose_spec (misses site)) ⟨t,lo,hi,a,b⟩

theorem both_colours_before_of_mask_hits (i : Int) (T E : Nat)
    (hit : ∀ (k h : Fin 6), k.val+(cert h).constrained ≤ 6 →
      ∃ (t : Nat) (j : Fin (cert h).constrained), T≤t ∧ t<E ∧
        cell t (i+k.val+j.val)=(cert h).mask.testBit j.val ∧
        cell (t+1) (i+k.val+j.val)=(cert h).mask.testBit j.val) : ∃ j : Fin 6,
    ∀ b : Bool, ∃ t, T≤t ∧ t<E ∧ cell t (i+j.val)=b ∧ cell (t+1) (i+j.val)=b := by
  exact both_colours_before_of_history_mask_hits cell i T E hit

/-- Both repeats occur in this one interval at the same site. Each witness
gives the tick on which its two-tick word starts. -/
theorem both_colours_before (i : Int) (T : Nat) : ∃ j : Fin 6,
    ∀ b : Bool, ∃ t, T≤t ∧ t<bandDeadline i T ∧ cell t (i+j.val)=b ∧ cell (t+1) (i+j.val)=b := by
  apply both_colours_before_of_mask_hits
  intro k h room
  have ⟨size,period,height⟩ := table_bounds h
  have left : -((i.natAbs+3 : Nat):Int)≤i+k.val := by cases i <;> simp_all [Int.natAbs] <;> omega
  have right : i+k.val≤((i.natAbs+3 : Nat):Int) := by cases i <;> simp_all [Int.natAbs] <;> omega
  exact (cert h).deadline (checked h) (i+k.val) T height period left right

end DoubletBand

end Ruliology.CellularAutomata.Rule30TemporalPairs
