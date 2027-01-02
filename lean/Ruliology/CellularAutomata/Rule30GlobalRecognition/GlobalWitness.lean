module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.PeriodicAgreement
public import Ruliology.CellularAutomata.Rule30Certificates.GlobalRecognition.HalflineData
public import Ruliology.CellularAutomata.Rule30GlobalRecognition.CenterBridge

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition

/-! All-time seven-witness packing theorem for nonadaptive center observations.
This is independent of the number of global trace classes. -/
namespace GlobalWitness

open GlobalRecognition HalflineCheck HalflineData PeriodicAgreement

def slot1 (t : Nat) : Prop := t = 1
def slot2 (t : Nat) : Prop := t = 2
def slot3 (t : Nat) : Prop := t = 3
def slot4 (t : Nat) : Prop := t = 4
def slot5 (t : Nat) : Prop := 7 ≤ t ∧ t % 4 = 3
def slot6 (t : Nat) : Prop := 5 ≤ t ∧ t % 4 = 1
def slot7 (t : Nat) : Prop := 10 ≤ t ∧ t % 2 = 0

def slots : List (Nat → Prop) := [slot1,slot2,slot3,slot4,slot5,slot6,slot7]

/-- Actual finite samples agree with the kernel-checked table. -/
theorem table_center (r t : Nat) (hr : r < 256) (ht : t < 27) :
    evolve r t 0 = (DecisionQuotient.table[r]!).testBit t := by
  rw [← CenterBridge.center_eq, ← DecisionQuotient.signature_bit r t ht,
    DecisionQuotient.table_check ⟨r,hr⟩]

private theorem prefix_table (r s K : Nat) (hr : r < 256) (hs : s < 256) (hK : K ≤ 27)
    (guard : Nat → Prop)
    (h : ∀ i : Fin K, guard i.val →
      (DecisionQuotient.table[r]!).testBit i.val = (DecisionQuotient.table[s]!).testBit i.val) :
    ∀ t, t < K → guard t → evolve r t 0 = evolve s t 0 := by
  intro t ht hg
  rw [table_center r t hr (by omega),table_center s t hs (by omega)]
  exact h ⟨t,ht⟩ hg

/-- Rule 0 and 6 may differ only at time 1. -/
theorem pair0_outside (t : Nat) (h : ¬slot1 t) : evolve 0 t 0 = evolve 6 t 0 := by
  by_cases ht : t < 2
  · exact prefix_table 0 6 2 (by decide) (by decide) (by decide)
      (fun k => k ≠ 1) (by decide +kernel) t ht h
  · exact cert_pair_after cert000 cert006 cert000_valid cert006_valid
      2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) t (by omega)

/-- Rule 1 and 91 may differ only at time 2. -/
theorem pair1_outside (t : Nat) (h : ¬slot2 t) : evolve 1 t 0 = evolve 91 t 0 := by
  by_cases ht : t < 3
  · exact prefix_table 1 91 3 (by decide) (by decide) (by decide)
      (fun k => k ≠ 2) (by decide +kernel) t ht h
  · exact cert_pair_after cert001 cert143 cert001_valid cert143_valid
      3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) t (by omega)

/-- Rule 41 and 59 may differ only at time 3. -/
theorem pair2_outside (t : Nat) (h : ¬slot3 t) : evolve 41 t 0 = evolve 59 t 0 := by
  by_cases ht : t < 4
  · exact prefix_table 41 59 4 (by decide) (by decide) (by decide)
      (fun k => k ≠ 3) (by decide +kernel) t ht h
  · exact cert_pair_after cert140 cert141 cert140_valid cert141_valid
      4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) t (by omega)

/-- Rule 9 and 41 may differ only at time 4. -/
theorem pair3_outside (t : Nat) (h : ¬slot4 t) : evolve 9 t 0 = evolve 41 t 0 := by
  by_cases ht : t < 5
  · exact prefix_table 9 41 5 (by decide) (by decide) (by decide)
      (fun k => k ≠ 4) (by decide +kernel) t ht h
  · exact cert_pair_after cert142 cert140 cert142_valid cert140_valid
      5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) t (by omega)

/-- Rule 129 and 233 agree outside t >= 7, t = 3 mod 4.
The partial Rule129 word certifies only the three other residues, which suffices. -/
theorem pair4_outside (t : Nat) (h : ¬slot5 t) : evolve 129 t 0 = evolve 233 t 0 := by
  by_cases ht : t < 7
  · exact prefix_table 129 233 7 (by decide) (by decide) (by decide)
      (fun _ => True) (by decide +kernel) t ht trivial
  · have hm : t%4 ≠ 3 := by
      intro he
      exact h ⟨by omega,he⟩
    exact cert_pair_after_mod cert134 cert135 cert134_valid cert135_valid
      7 64 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) t (by omega) hm

/-- Rule 37 and 158 agree outside t >= 5, t = 1 mod 4. -/
theorem pair5_outside (t : Nat) (h : ¬slot6 t) : evolve 37 t 0 = evolve 158 t 0 := by
  by_cases ht : t < 5
  · exact prefix_table 37 158 5 (by decide) (by decide) (by decide)
      (fun _ => True) (by decide +kernel) t ht trivial
  · have hm : t%4 ≠ 1 := by
      intro he
      exact h ⟨by omega,he⟩
    exact cert_pair_after_mod cert136 cert137 cert136_valid cert137_valid
      5 16 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) t (by omega) hm

/-- Rule 107 and 139 agree outside even t >= 10. -/
theorem pair6_outside (t : Nat) (h : ¬slot7 t) : evolve 107 t 0 = evolve 139 t 0 := by
  by_cases ht : t < 10
  · exact prefix_table 107 139 10 (by decide) (by decide) (by decide)
      (fun _ => True) (by decide +kernel) t ht trivial
  · have hm : t%2 ≠ 0 := by
      intro he
      exact h ⟨by omega,he⟩
    exact cert_pair_after_mod cert138 cert139 cert138_valid cert139_valid
      10 8 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) t (by omega) hm

private theorem different_at (r s t : Nat) (hr : r < 256) (hs : s < 256) (ht : t < 27)
    (h : (DecisionQuotient.table[r]!).testBit t ≠ (DecisionQuotient.table[s]!).testBit t) :
    evolve r t 0 ≠ evolve s t 0 := by
  rw [table_center r t hr ht,table_center s t hs ht]
  exact h

theorem pair0_diff : evolve 0 1 0 ≠ evolve 6 1 0 :=
  different_at 0 6 1 (by decide) (by decide) (by decide) (by decide +kernel)
theorem pair1_diff : evolve 1 2 0 ≠ evolve 91 2 0 :=
  different_at 1 91 2 (by decide) (by decide) (by decide) (by decide +kernel)
theorem pair2_diff : evolve 41 3 0 ≠ evolve 59 3 0 :=
  different_at 41 59 3 (by decide) (by decide) (by decide) (by decide +kernel)
theorem pair3_diff : evolve 9 4 0 ≠ evolve 41 4 0 :=
  different_at 9 41 4 (by decide) (by decide) (by decide) (by decide +kernel)
theorem pair4_diff : evolve 129 7 0 ≠ evolve 233 7 0 :=
  different_at 129 233 7 (by decide) (by decide) (by decide) (by decide +kernel)
theorem pair5_diff : evolve 37 5 0 ≠ evolve 158 5 0 :=
  different_at 37 158 5 (by decide) (by decide) (by decide) (by decide +kernel)
theorem pair6_diff : evolve 107 10 0 ≠ evolve 139 10 0 :=
  different_at 107 139 10 (by decide) (by decide) (by decide) (by decide +kernel)

theorem slots_disjoint : slots.Pairwise DisjointSet := by
  simp [slots,List.pairwise_cons,DisjointSet,slot1,slot2,slot3,slot4,slot5,slot6,slot7]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro x h1 h2 h3 <;> omega

/-- A global fixed recognition set may use any finite list of times, not
restricted to the finite horizon of the original decision quotient. -/
def GlobalFixedRecognizes (q : List Nat) : Prop :=
  ∀ r s, r < 256 → s < 256 →
    (∀ t, t ∈ q → evolve r t 0 = evolve s t 0) →
    (∀ t, evolve r t 0 = evolve s t 0)

private theorem hit_slot (q : List Nat) (h : GlobalFixedRecognizes q)
    (r s : Nat) (hr : r < 256) (hs : s < 256) (slot : Nat → Prop)
    (outside : ∀ t, ¬ slot t → evolve r t 0 = evolve s t 0)
    (different : ∃ t, evolve r t 0 ≠ evolve s t 0) :
    ∃ t, slot t ∧ t ∈ q := by
  apply Classical.byContradiction
  intro hno
  have agree : ∀ t, t ∈ q → evolve r t 0 = evolve s t 0 := by
    intro t ht
    exact outside t (fun hs' => hno ⟨t,hs',ht⟩)
  obtain ⟨t,ht⟩ := different
  exact ht (h r s hr hs agree t)

theorem global_fixed_lower (q : List Nat) (h : GlobalFixedRecognizes q) : 7 ≤ q.length := by
  have hit : GlobalRecognition.Hits slots q := by
    intro d hd
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hit_slot q h 0 6 (by decide) (by decide) slot1 pair0_outside ⟨1,pair0_diff⟩
    · exact hit_slot q h 1 91 (by decide) (by decide) slot2 pair1_outside ⟨2,pair1_diff⟩
    · exact hit_slot q h 41 59 (by decide) (by decide) slot3 pair2_outside ⟨3,pair2_diff⟩
    · exact hit_slot q h 9 41 (by decide) (by decide) slot4 pair3_outside ⟨4,pair3_diff⟩
    · exact hit_slot q h 129 233 (by decide) (by decide) slot5 pair4_outside ⟨7,pair4_diff⟩
    · exact hit_slot q h 37 158 (by decide) (by decide) slot6 pair5_outside ⟨5,pair5_diff⟩
    · exact hit_slot q h 107 139 (by decide) (by decide) slot7 pair6_outside ⟨10,pair6_diff⟩
  simpa [slots] using GlobalRecognition.packing_bound slots q slots_disjoint hit

#print axioms global_fixed_lower
end GlobalWitness

end Ruliology.CellularAutomata.Rule30GlobalRecognition
