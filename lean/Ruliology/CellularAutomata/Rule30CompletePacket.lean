module

public import Ruliology.CellularAutomata.Rule30Certificates.CompletePacket

/-!
# A two-site gap carries an entire sixteen-root center packet

For every source age s ≥ 1025 congruent to 1 modulo 16, the two sides of
the gap [173−s,174−s] on row s+66 delimit exactly the physical center interval
for roots s through s+15. Fifteen intervals are empty. The surviving interval
may also be empty. The proof continues equal western cuts through the same
physical cells to site zero. Problem 1 and unbounded abelian complexity remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CompletePacket

open Clock Input Rule30RowForest

private theorem cut_add (v : Nat) (x : Int) (k j : Nat) :
    cut v x (k+j) = physicalSweep (x+(k:Int)) (cut v x k) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change advance (x+((k+j:Nat):Int)) (cut v x (k+j)) =
      advance (x+(k:Int)+(j:Int)) (physicalSweep (x+(k:Int)) (cut v x k) j)
    rw [ih]
    congr 1
    omega

/-- Continuation from the common column boundary after offset 195 to site zero. -/
def centerTail (s t : Nat) := physicalSweep (196-(s:Int)) (s+t) (s-195)

private theorem root_end (s q : Nat) (late : 1025 ≤ s)
    (phase : s%8=1) (hq : q≤8) :
    clearance (s-1+q) = if q=0 then centerTail s 73 else centerTail s 83 := by
  rw [clearance,show s-1+q+1 = (195+q)+(s-195) by omega,cut_add,cohort_cuts s q late phase hq]
  rw [show (-((s-1+q:Nat):Int)) + ((195+q:Nat):Int) = 196-(s:Int) by omega]
  split <;> rfl

private theorem daughter_end_aux (s h k v a : Nat) (late : 1025 ≤ s)
    (off : h+k=196) (bound : cut v ((h:Int)-s) k = s+a) :
    cut v ((h:Int)-s) (s+1-h) = centerTail s a := by
  rw [show s+1-h=k+(s-195) by omega,cut_add,bound]
  rw [show (h:Int)-s+(k:Int) = 196-(s:Int) by omega]
  rfl

private theorem daughter_joins (s : Nat) (late : 1025 ≤ s) (res : s%16=1) :
    centerTail s 77 = centerTail s 83 := by
  obtain ⟨_,h⟩ := physical_one s late res
  have met := h.2.1.trans h.2.2.symm
  have done := persist_from _ met (s-195-106)
  simpa only [centerTail,show 106+(s-195-106)=s-195 by omega] using done

private theorem whole_joins (s : Nat) (late : 1025 ≤ s) (res : s%16=9) :
    centerTail s 73 = centerTail s 83 := by
  obtain ⟨_,_,_,h⟩ := physical_nine s late res
  have met := h.1.trans h.2.2.symm
  have done := persist_from _ met (s-195-510)
  simpa only [centerTail,show 510+(s-195-510)=s-195 by omega] using done

private theorem first_eight (s : Nat) (late : 1025 ≤ s) (phase : s%8=1) :
    clearance (s-1) = centerTail s 73 ∧
    ∀ j < 8, clearance (s+j) = centerTail s 83 := by
  constructor
  · simpa using root_end s 0 late phase (by decide)
  · intro j hj
    have h := root_end s (j+1) late phase (by omega)
    simpa only [show s-1+(j+1)=s+j by omega, Nat.add_one_ne_zero, ite_false] using h

/-- The complete original center packet is the interval cut out by the two
sides of the physical two-site daughter on row s+66. The west side clears last. -/
theorem complete_slab (s : Nat) (late : 1025 ≤ s) (res : s%16=1) :
    clearance (s-1) = cut (s+66) (175-(s:Int)) (s-174) ∧
    clearance s = cut (s+66) (173-(s:Int)) (s-172) := by
  have phase : s%8=1 := by omega
  obtain ⟨older,others⟩ := first_eight s late phase
  have newer := others 0 (by decide)
  obtain ⟨right,left,_,_⟩ := daughter_cuts s late phase
  have a := daughter_end_aux s 175 21 (s+66) 73 late (by decide) right
  have b := daughter_end_aux s 173 23 (s+66) 77 late (by decide) left
  rw [show s+1-175=s-174 by omega] at a
  rw [show s+1-173=s-172 by omega] at b
  exact ⟨older.trans a.symm, (newer.trans (daughter_joins s late res).symm).trans b.symm⟩

/-- Every one of the following fifteen source slots clears at exactly the
same center age as s. Thus all fifteen intervals have duration zero. -/
theorem fifteen_empty (s : Nat) (late : 1025 ≤ s) (res : s%16=1) (j : Nat) (hj : j≤15) :
    clearance (s+j) = clearance s := by
  obtain ⟨_,block⟩ := first_eight s late (by omega)
  have endOne := block 0 (by decide)
  by_cases small : j<8
  · exact (block j small).trans endOne.symm
  · obtain ⟨startNine,blockNine⟩ := first_eight (s+8) (by omega) (by omega)
    have startEq := block 7 (by decide)
    rw [show s+8-1=s+7 by omega] at startNine
    have endEq := blockNine (j-8) (by omega)
    rw [show s+8+(j-8)=s+j by omega] at endEq
    calc clearance (s+j) = centerTail (s+8) 83 := endEq
         _ = centerTail (s+8) 73 := (whole_joins (s+8) (by omega) (by omega)).symm
         _ = clearance (s+7) := startNine.symm
         _ = clearance s := startEq.trans endOne.symm

/-- At every age from the daughter snapshot onward, the original center
packet's white readings are exactly the physical slab's marked whites. -/
theorem complete_white_readings (s n : Nat) (late : 1025 ≤ s) (res : s%16=1) :
    (marked (s+66) (173-(s:Int)) n 0 ∧ ¬marked (s+66) (175-(s:Int)) n 0) ↔
    Ruliology.CellularAutomata.Rule30Jen.cell (s+66+n) 0 = false ∧
      clearance (s-1) ≤ s+66+n ∧ s+66+n < clearance s := by
  obtain ⟨right,left⟩ := complete_slab s late res
  rw [right,left]
  exact slab_interval (s+66) n _ _ 0 (s-172) (s-174)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem cut_age (v : Nat) (k : Int) (n : Nat) : v ≤ cut v k n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [cut,advance]; split <;> omega

/-- Absolute ages in the complete sixteen-root group, including those before
the snapshot. A white in it has a unique elapsed age on the two-site slab. -/
theorem cohort_white_iff (s t : Nat) (late : 1025 ≤ s) (res : s%16=1) :
    (Ruliology.CellularAutomata.Rule30Jen.cell t 0 = false ∧
      clearance (s-1) ≤ t ∧ t < clearance (s+15)) ↔
    ∃ n, t=s+66+n ∧ marked (s+66) (173-(s:Int)) n 0 ∧
      ¬marked (s+66) (175-(s:Int)) n 0 := by
  rw [fifteen_empty s late res 15 (by decide)]
  constructor
  · intro h
    have bound : s+66 ≤ clearance (s-1) := by
      rw [(complete_slab s late res).1]
      exact cut_age _ _ _
    have age : t=s+66+(t-(s+66)) := by omega
    refine ⟨t-(s+66),age,(complete_white_readings _ _ late res).mpr ?_⟩
    rwa [← age]
  · rintro ⟨n,rfl,m⟩
    exact (complete_white_readings _ _ late res).mp m

/-- All fixed-center ticks in the sixteen-root cohort are between the two
actual transported fronts. This includes every black reading in the group. -/
theorem cohort_all_ticks (s t : Nat) (late : 1025 ≤ s) (res : s%16=1) :
    (clearance (s-1) ≤ t ∧ t < clearance (s+15)) ↔
    ∃ n, t=s+66+n ∧ seen (s+66) (173-(s:Int)) n 0 ∧
      ¬seen (s+66) (175-(s:Int)) n 0 := by
  obtain ⟨right,left⟩ := complete_slab s late res
  rw [fifteen_empty s late res 15 (by decide),right,left]
  have interval (n : Nat) :
      (seen (s+66) (173-(s:Int)) n 0 ∧ ¬seen (s+66) (175-(s:Int)) n 0) ↔
      cut (s+66) (175-(s:Int)) (s-174) ≤ s+66+n ∧
        s+66+n < cut (s+66) (173-(s:Int)) (s-172) := by
    have west := first_clearance (s+66) (173-(s:Int)) (s-172) n (by omega) (by omega)
    have east := first_clearance (s+66) (175-(s:Int)) (s-174) n (by omega) (by omega)
    rw [show 173-(s:Int)+((s-172:Nat):Int)-1=0 by omega] at west
    rw [show 175-(s:Int)+((s-174:Nat):Int)-1=0 by omega] at east
    rw [west,east]
    omega
  constructor
  · intro h
    have bound := cut_age (s+66) (175-(s:Int)) (s-174)
    have age : t=s+66+(t-(s+66)) := by omega
    refine ⟨t-(s+66),age,(interval _).mpr ?_⟩
    rwa [← age]
  · rintro ⟨n,rfl,h⟩
    exact (interval n).mp h

end Ruliology.CellularAutomata.Rule30CompletePacket
