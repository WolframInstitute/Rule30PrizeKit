module

public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Beside black pairs the column decides whether its neighbors differ

Let every black run of column `i` have length exactly two from some tick on, with white runs of any
length and no period assumed. If the right neighbor is black at the first tick of one black run,
then from there on the two neighbors of column `i` have the same color exactly if column `i` is white
now and at the next tick (`law`). The right neighbor is then black at the first tick of every black
run, white at the second, and black at every white tick except perhaps the first of its run
(`after_white`, `second_black`).

If column `i` is eventually periodic in a configuration with a leftmost black cell, such a start
exists (`exists_start`), so the XOR of the two neighbors is eventually periodic
(`periodic_law`, `center_law`). For the word `011` this is
`Rule30EtherThreeSkeleton.col_m1_eq_not_p1_all_phases_011`.

**Proof.** Beside a first black tick with a black right neighbor, the right neighbor is white one
tick later. After that second black tick, at the first white tick, one of the next two cells to the
right is black. So the right neighbor is black one tick later and stays black beside white. Without
a start the right neighbor would be white at every white tick, against masked Jen.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30BlackPairs

open Rule30Jen Rule30Realization Rule30FiniteConfigs

/-- From tick `T` on, every black run that starts has length exactly two. -/
def Pairs (c : Nat → Bool) (T : Nat) : Prop :=
  ∀ t, T ≤ t → c t = false → c (t + 1) = true → c (t + 2) = true ∧ c (t + 3) = false

/-- The three situations: first black tick, second black tick, white tick. -/
def Phase (x : Int → Bool) (i : Int) (t : Nat) : Prop :=
  (evol x t i = true ∧ evol x t (i + 1) = true ∧ evol x (t + 1) i = true ∧
    evol x (t + 2) i = false) ∨
  (evol x t i = true ∧ evol x t (i + 1) = false ∧ evol x (t + 1) i = false) ∨
  (evol x t i = false ∧ (evol x t (i + 1) || evol x t (i + 2)) = true)

theorem right (x : Int → Bool) (i : Int) (t : Nat) :
    evol x (t + 1) (i + 1) = xor (evol x t i) (evol x t (i + 1) || evol x t (i + 2)) := by
  show rule (evol x t (i + 1 - 1)) (evol x t (i + 1)) (evol x t (i + 1 + 1)) = _
  rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
  rfl

theorem second (x : Int → Bool) (i : Int) (t : Nat) :
    evol x (t + 1) (i + 2) = xor (evol x t (i + 1)) (evol x t (i + 2) || evol x t (i + 3)) := by
  show rule (evol x t (i + 2 - 1)) (evol x t (i + 2)) (evol x t (i + 2 + 1)) = _
  rw [show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 = i + 3 by omega]
  rfl

section
variable {x : Int → Bool} {i : Int} {T : Nat} (hp : Pairs (fun t => evol x t i) T)
include hp

theorem phase_step {t : Nat} (ht : T ≤ t) (h : Phase x i t) : Phase x i (t + 1) := by
  rcases h with ⟨c0, r0, c1, c2⟩ | ⟨c0, r0, c1⟩ | ⟨c0, r0⟩
  · exact .inr (.inl ⟨c1, by rw [right, c0, r0]; rfl, c2⟩)
  · refine .inr (.inr ⟨c1, ?_⟩)
    rw [right, second, c0, r0]
    cases evol x t (i + 2) <;> simp
  · have r1 : evol x (t + 1) (i + 1) = true := by rw [right, c0, r0]; rfl
    cases c1 : evol x (t + 1) i
    · exact .inr (.inr ⟨c1, by rw [r1]; rfl⟩)
    · have h2 := hp t ht c0 c1
      exact .inl ⟨c1, r1, h2.1, h2.2⟩

theorem phases {s : Nat} (hs : T ≤ s) (h : Phase x i s) : ∀ t, s ≤ t → Phase x i t := by
  intro t ht
  induction ht with
  | refl => exact h
  | step hle ih => exact phase_step hp (Nat.le_trans hs hle) ih

/-- A first black tick with a black right neighbor. -/
theorem start_phase {s : Nat} (hs : T ≤ s) (w : evol x s i = false) (b : evol x (s + 1) i = true)
    (r : evol x (s + 1) (i + 1) = true) : Phase x i (s + 1) :=
  .inl ⟨b, r, (hp s hs w b).1, (hp s hs w b).2⟩

/-- **The law.** After a start, the neighbors of column `i` differ exactly if column `i` is black now
or at the next tick. -/
theorem law {s : Nat} (hs : T ≤ s) (w : evol x s i = false) (b : evol x (s + 1) i = true)
    (r : evol x (s + 1) (i + 1) = true) : ∀ t, s + 1 ≤ t →
    xor (evol x t (i - 1)) (evol x t (i + 1)) = (evol x t i || evol x (t + 1) i) := by
  intro t ht
  rw [evol_left]
  rcases phases hp (by omega) (start_phase hp hs w b r) t ht with
    ⟨c0, r0, c1, -⟩ | ⟨c0, r0, c1⟩ | ⟨c0, -⟩
  · rw [c0, r0, c1]; rfl
  · rw [c0, r0, c1]; rfl
  · rw [c0]; cases evol x (t + 1) i <;> cases evol x t (i + 1) <;> rfl

/-- At the second tick of a black run the right neighbor is white. -/
theorem second_black {s : Nat} (hs : T ≤ s) (w : evol x s i = false) (b : evol x (s + 1) i = true)
    (r : evol x (s + 1) (i + 1) = true) {t : Nat} (ht : s + 1 ≤ t) (h0 : evol x t i = true)
    (h1 : evol x (t + 1) i = false) : evol x t (i + 1) = false := by
  rcases phases hp (by omega) (start_phase hp hs w b r) t ht with
    ⟨-, -, c, -⟩ | ⟨-, r0, -⟩ | ⟨c, -⟩
  · rw [h1] at c; cases c
  · exact r0
  · rw [h0] at c; cases c

/-- One tick after a white tick the right neighbor is black. -/
theorem after_white {s : Nat} (hs : T ≤ s) (w : evol x s i = false) (b : evol x (s + 1) i = true)
    (r : evol x (s + 1) (i + 1) = true) {t : Nat} (ht : s + 1 ≤ t) (h0 : evol x t i = false) :
    evol x (t + 1) (i + 1) = true := by
  rcases phases hp (by omega) (start_phase hp hs w b r) t ht with ⟨c, -⟩ | ⟨c, -⟩ | ⟨-, r0⟩
  · rw [h0] at c; cases c
  · rw [h0] at c; cases c
  · rw [right, h0, r0]; rfl

end

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- Beside an eventually periodic column a start exists, after every tick. -/
theorem exists_start (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (T : Nat) :
    ∃ s, T ≤ s ∧ evol x s i = false ∧ evol x (s + 1) i = true ∧ evol x (s + 1) (i + 1) = true := by
  apply Classical.byContradiction
  intro no
  have black : ∀ t, ∃ k, evol x (t + k) i = true := by
    intro t
    apply Classical.byContradiction
    intro h
    refine no_column_eventually_constant hlo hzero i ⟨t, false, fun u hu => ?_⟩
    cases e : evol x u i
    · rfl
    · exact absurd ⟨u - t, by rw [show t + (u - t) = u by omega]; exact e⟩ h
  have white : ∀ k t, T ≤ t → evol x t i = false → evol x (t + k) i = true →
      evol x t (i + 1) = false := by
    intro k
    induction k with
    | zero => intro t _ h0 h1; rw [Nat.add_zero, h0] at h1; cases h1
    | succ k ih =>
      intro t ht h0 h1
      have next : evol x (t + 1) (i + 1) = false := by
        cases c : evol x (t + 1) i
        · exact ih (t + 1) (by omega) c (by rwa [show t + 1 + k = t + (k + 1) by omega])
        · cases r : evol x (t + 1) (i + 1)
          · rfl
          · exact absurd ⟨t, ht, h0, c, r⟩ no
      rw [right, h0] at next
      cases r : evol x t (i + 1)
      · rfl
      · rw [r] at next; cases next
  obtain ⟨S, P, hP, h⟩ := hc
  refine Rule30FiniteMaskedJen.masked_jen hlo hzero i (T := max S T) hP
    (fun t ht => h t (by omega)) (fun t ht h0 => ?_)
  have h1 : evol x (t + P) i = false := (h t (by omega)).trans h0
  obtain ⟨k, hk⟩ := black t
  obtain ⟨l, hl⟩ := black (t + P)
  rw [white k t (by omega) h0 hk, white l (t + P) (by omega) h1 hl]

/-- **Periodic columns with black pairs.** The XOR of the two neighbors is decided by the column. -/
theorem periodic_law (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (T : Nat)
    (hp : Pairs (fun t => evol x t i) T) : ∃ S, ∀ t, S ≤ t →
    xor (evol x t (i - 1)) (evol x t (i + 1)) = (evol x t i || evol x (t + 1) i) := by
  obtain ⟨s, hs, w, b, r⟩ := exists_start hlo hzero i hc T
  exact ⟨s + 1, law hp hs w b r⟩

end

/-- The single black cell: if the center is eventually periodic and all its black runs have length
two from some tick on, cells `-1` and `1` agree exactly if the center is white now and next. -/
theorem center_law (hc : EventuallyPeriodic fun t => cell t 0) (T : Nat)
    (hp : Pairs (fun t => cell t 0) T) : ∃ S, ∀ t, S ≤ t →
    xor (cell t (-1)) (cell t 1) = (cell t 0 || cell (t + 1) 0) := by
  have h := periodic_law (x := seed) (lo := 0) (by decide) (fun p hp => by simp [seed]; omega) 0
    (by simpa only [evol_seed] using hc) T (by simpa only [evol_seed] using hp)
  simpa only [evol_seed, Int.zero_sub, Int.zero_add] using h

end Rule30BlackPairs
end Ruliology.CellularAutomata
