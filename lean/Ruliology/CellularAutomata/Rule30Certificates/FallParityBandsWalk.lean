module

public import Ruliology.CellularAutomata.Rule30FallParities
import all Ruliology.CellularAutomata.Rule30FallParities
import all Ruliology.CellularAutomata.Rule30Certificates.FallParityData

/-! The physical strip. After a cutoff, a band of singleton columns that each keep to one fall parity follows the strip graph
with free exterior cells (`physical_calendar`). A pair that a strip certificate makes periodic cannot occur on the seed
(`no_physical_pair`), and a padded exclusion applies at any column (`no_padded_calendar`). -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FallParities

open Rule30FallResidues Rule30StripCertificates Rule30Jen

/-- A pair predicted periodic by a strip certificate cannot occur on the seed,
even when the two sites lie in the padding beyond the constrained columns. -/
theorem no_physical_pair (w s : Nat) (i : Int) :
    ¬ PairAny w (fun t => rowW w (s+t) i) := by
  rintro ⟨j, L, N, hL, hj, per⟩
  have periodic (k : Nat) (hk : k+ j < w)
      (h : ∀ t, N ≤ t → (rowW w (s+(t+L)) i).testBit (k+j) =
                         (rowW w (s+t) i).testBit (k+j)) :
      EventuallyPeriodic (fun t => cell t (i+(k+j : Nat))) := by
    refine ⟨s+N, L, hL, fun t ht => ?_⟩
    have e := h (t-s) (by omega)
    rw [rowW_bit _ _ _ _ hk, rowW_bit _ _ _ _ hk,
      show s+(t-s+L)=t+L by omega, show s+(t-s)=t by omega] at e
    exact e
  apply not_adjacent (i+j)
  · simpa using periodic 0 (by omega) (fun t ht => by simpa using (pair_bits (per t ht)).1)
  · simpa [Int.add_assoc, Nat.add_comm] using periodic 1 (by omega)
      (fun t ht => by simpa [Nat.add_comm] using (pair_bits (per t ht)).2)

theorem rowW_project (w e t : Nat) (i : Int) :
    rowW (w+e) t i % 2^w = rowW w t i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < w
  · simp [hj, rowW_bit _ _ _ _ (show j<w+e by omega), rowW_bit _ _ _ _ hj]
  · simp [hj, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rowW_lt w t i)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w≤j)))]

theorem physical_successor (w s : Nat) (i : Int) (t : Nat) :
    rowW w (s+(t+1)) i ∈ successors w (rowW w (s+t) i) :=
  mem_successors.mpr ⟨_, _, by simpa [Nat.add_assoc] using rowW_step w (s+t) i⟩

/-- If a column fails one cofinal parity then after a cutoff all its falls
have one common parity. A column with finitely many falls is included. -/
theorem late_single_parity {i : Int}
    (h : ¬ (Cofinal i (0 : Fin 2) ∧ Cofinal i (1 : Fin 2))) :
    ∃ (a : Fin 2) (B : Nat), ∀ t, B ≤ t → Fall i t → t%2 = a.val := by
  classical
  have miss (p : Fin 2) (hm : ¬ Cofinal i p) :
      ∃ B, ∀ t, B ≤ t → Fall i t → t%2 ≠ p.val := by
    unfold Cofinal at hm
    exact Classical.byContradiction fun hn => hm fun B =>
      Classical.byContradiction fun hb =>
        hn ⟨B, fun t ht hf eq => hb ⟨t,ht,eq,hf⟩⟩
  by_cases h0 : Cofinal i (0 : Fin 2)
  · obtain ⟨B,hB⟩ := miss 1 (fun h1 => h ⟨h0,h1⟩)
    exact ⟨0,B,fun t ht hf => by have := hB t ht hf; change t%2 ≠ 1 at this; change t%2=0; omega⟩
  · obtain ⟨B,hB⟩ := miss 0 h0
    exact ⟨1,B,fun t ht hf => by have := hB t ht hf; change t%2 ≠ 0 at this; change t%2=1; omega⟩

/-- Normalise the calendar by moving the common physical time origin. This
applies equally to stripped and extended physical graphs. -/
theorem physical_calendar {w : Nat} (hw : 0<w) (i : Int)
    (none : ∀ j : Fin w, ¬ (Cofinal (i+j.val) (0 : Fin 2) ∧ Cofinal (i+j.val) (1 : Fin 2))) :
    ∃ s a, Valid w 2 a ∧ a 0=0 ∧ Run w 2 a (fun t => rowW w (s+t) i) := by
  classical
  have single (j : Fin w) := late_single_parity (none j)
  let p (j : Fin w) := Classical.choose (single j)
  let B (j : Fin w) := Classical.choose (Classical.choose_spec (single j))
  obtain ⟨M,hM⟩ := common_boundW B
  let q := (p ⟨0,hw⟩).val
  let s := 2*M+q
  let a (j : Nat) := if hj : j<w then rotate 2 q (p ⟨j,hj⟩).val else 0
  have hq : q < 2 := (p ⟨0,hw⟩).isLt
  refine ⟨s,a,(fun j hj => by simpa [a,hj] using rotate_lt hq (p ⟨j,hj⟩).isLt),
    by simp [a,hw,q,rotate], fun t => rowW_lt _ _ _, fun t => ?_⟩
  refine ⟨physical_successor _ _ _ _, (fits_iff _ _ _).mpr ?_⟩
  intro j on off
  have hj : j < w := by
    apply Classical.byContradiction
    intro hn
    have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rowW_lt w (s+t) i)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w≤j)))
    simp [z] at on
  have fall : Fall (i+j) (s+t) := by
    rw [rowW_bit _ _ _ _ hj] at on off
    exact ⟨on,by simpa [Nat.add_assoc] using off⟩
  have start := hM ⟨j,hj⟩
  have absPhase := Classical.choose_spec (Classical.choose_spec (single ⟨j,hj⟩))
    (s+t) (by change B ⟨j,hj⟩ ≤ 2*M+q+t; omega) fall
  change (s+t)%2 = (p ⟨j,hj⟩).val at absPhase
  rw [permit_bit, decide_eq_true_eq]
  refine ⟨hj,?_⟩
  simp only [a,dite_eq_left hj]
  apply Eq.symm
  apply (rotate_add_iff hq (p ⟨j,hj⟩).isLt (Nat.mod_lt t (by decide))).mp
  dsimp [s] at absPhase
  omega

/-- Apply a padded graph exclusion to the actual strip at any column. -/
theorem no_padded_calendar {w e s : Nat} {a : Nat → Nat} (i : Int)
    (run : Run w 2 a (fun t => rowW w (s+t) i))
    (exclude : ∀ x : Nat → Nat, (∀ t, x t < 2^(w+e)) →
      (∀ t, x (t+1) ∈ successors (w+e) (x t)) →
      Run w 2 a (fun t => x t % 2^w) → PairAny (w+e) x) : False := by
  apply no_physical_pair (w+e) s i
  apply exclude _ (fun t => rowW_lt _ _ _) (physical_successor _ _ _)
  simpa only [rowW_project] using run

def residual23 : List (List Nat) := [[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Only the six calendars in the width-23 residual list of `Rule30FallParities` need a new proof. -/
theorem parity23_of_residual
    (eliminate : ∀ l ∈ residual23, ∀ (s : Nat) (i : Int),
      ¬ Run 23 2 (fun j => l.getD j 0) (fun t => rowW 23 (s+t) i)) (i : Int) :
    ∃ j : Fin 23, Cofinal (i+j.val) (0 : Fin 2) ∧ Cofinal (i+j.val) (1 : Fin 2) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨s,a,valid,zero,run⟩ := physical_calendar (by decide : 0<23) i
    (fun j hj => h ⟨j,hj⟩)
  rcases cls23 a valid zero with good | listed
  · exact no_physical_pair _ _ _ (good _ run)
  · exact eliminate _ listed s i (run_congr (fun _ hj => (labelsOf_getD hj).symm) run)

end Ruliology.CellularAutomata.Rule30FallParities
