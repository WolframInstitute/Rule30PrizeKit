module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Same-phase forks and Problem 1

If the center column is `P`-periodic from time `T`, two times `a, b ≥ T` with `P ∣ b - a`
see the same center from then on. If their rows agree on the cells `0, -1, …, -w` and differ
at `-(w+1)`, the first difference moves one cell east per tick (left permutivity), reaches
cell `-1` after `w` ticks, and then, if the center is black at `a + w`, black absorption makes
the next centers differ. So such a fork cannot exist (`no_fork_of_centers`).

Consequently Problem 1 follows if for every `N ≥ 1` there is a fork of width a multiple of `N`
between two times `t ≥ N` and `t + k N` with black center at `t` (`problem1_of_same_phase_forks`).

**Relation to `Rule30CoincidentForks`.** That module's `west_before_east_impossible` compares the
nearest west and east disagreements of two histories. Here no east hypothesis is made: the two
rows agree on the cells `0, -1, …, -w`, the center is black when the west front arrives, and the
same phase comes from the assumed period. The new part is the bridge
`problem1_of_same_phase_forks`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30SamePhaseFork

open Rule30Jen Rule30Prize

theorem cell_succ (t : Nat) (p : Int) :
    cell (t + 1) p = rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) := rfl

theorem xor_ne_of_ne {x x' : Bool} (y : Bool) (h : x ≠ x') : xor x y ≠ xor x' y := by
  cases x <;> cases x' <;> cases y <;> simp_all

/-- The first difference moves one cell east per tick while the centers agree. -/
theorem front_moves (a b w : Nat)
    (hc : ∀ i, i ≤ w → cell (a + i) 0 = cell (b + i) 0)
    (hW : ∀ j : Nat, j ≤ w → cell a (-(j : Int)) = cell b (-(j : Int)))
    (hd : cell a (-((w + 1 : Nat) : Int)) ≠ cell b (-((w + 1 : Nat) : Int))) :
    ∀ i, i ≤ w →
      (∀ j : Nat, j + i ≤ w → cell (a + i) (-(j : Int)) = cell (b + i) (-(j : Int))) ∧
      cell (a + i) (-((w + 1 - i : Nat) : Int)) ≠ cell (b + i) (-((w + 1 - i : Nat) : Int)) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun j hj => ?_, ?_⟩
    · simpa using hW j (by omega)
    · simpa using hd
  | succ i ih =>
    intro hi
    obtain ⟨heq, hne⟩ := ih (by omega)
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simpa using hc (i + 1) hi
      · rw [show a + (i + 1) = (a + i) + 1 by omega, show b + (i + 1) = (b + i) + 1 by omega,
          cell_succ, cell_succ]
        have h1 := heq (j + 1) (by omega)
        have h2 := heq j (by omega)
        have h3 := heq (j - 1) (by omega)
        have e1 : (-(j : Int)) - 1 = -((j + 1 : Nat) : Int) := by omega
        have e3 : (-(j : Int)) + 1 = -((j - 1 : Nat) : Int) := by omega
        rw [e1, e3, h1, h2, h3]
    · rw [show a + (i + 1) = (a + i) + 1 by omega, show b + (i + 1) = (b + i) + 1 by omega,
        cell_succ, cell_succ]
      have e1 : (-((w + 1 - (i + 1) : Nat) : Int)) - 1 = -((w + 1 - i : Nat) : Int) := by omega
      have e2 : -((w + 1 - (i + 1) : Nat) : Int) = -((w - i : Nat) : Int) := by omega
      have e3 : (-((w + 1 - (i + 1) : Nat) : Int)) + 1 = -((w - i - 1 : Nat) : Int) := by omega
      rw [e1, e3, e2, heq (w - i) (by omega), heq (w - i - 1) (by omega)]
      unfold rule
      exact xor_ne_of_ne _ hne

/-- **No same-phase fork under agreeing centers**: if the centers agree for `w + 2` ticks and
the center at `a + w` is black, rows agreeing on `0, …, -w` agree at `-(w+1)`. -/
theorem no_fork_of_centers (a b w : Nat)
    (hc : ∀ i, i ≤ w + 1 → cell (a + i) 0 = cell (b + i) 0)
    (hblack : cell (a + w) 0 = true)
    (hW : ∀ j : Nat, j ≤ w → cell a (-(j : Int)) = cell b (-(j : Int))) :
    cell a (-((w + 1 : Nat) : Int)) = cell b (-((w + 1 : Nat) : Int)) := by
  by_cases hd0 : cell a (-((w + 1 : Nat) : Int)) = cell b (-((w + 1 : Nat) : Int))
  · exact hd0
  exfalso
  have hd := hd0
  obtain ⟨heq, hne⟩ := front_moves a b w (fun i hi => hc i (by omega)) hW hd w (Nat.le_refl _)
  have hcw : cell (b + w) 0 = true := (hc w (by omega)) ▸ hblack
  have hnext := hc (w + 1) (Nat.le_refl _)
  rw [show a + (w + 1) = (a + w) + 1 by omega, show b + (w + 1) = (b + w) + 1 by omega,
    cell_succ, cell_succ, hblack, hcw] at hnext
  have hne' : cell (a + w) (0 - 1) ≠ cell (b + w) (0 - 1) := by
    simpa [show w + 1 - w = 1 by omega] using hne
  apply hne'
  unfold rule at hnext
  simpa using hnext

/-- Periodicity iterated: `center (s + m P) = center s` for `s ≥ T`. -/
theorem center_add_mul {T P : Nat} (hper : ∀ t, T ≤ t → center (t + P) = center t)
    (s : Nat) (hs : T ≤ s) : ∀ m, center (s + m * P) = center s := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show s + (m + 1) * P = (s + m * P) + P by rw [Nat.succ_mul]; omega, hper _ (by omega), ih]

/-- **Problem 1 from same-phase black forks.** -/
theorem problem1_of_same_phase_forks
    (h : ∀ N : Nat, 0 < N → ∃ t k w : Nat, N ≤ t ∧ N ∣ w ∧ center t = true ∧
      (∀ j : Nat, j ≤ w → cell t (-(j : Int)) = cell (t + k * N) (-(j : Int))) ∧
      cell t (-((w + 1 : Nat) : Int)) ≠ cell (t + k * N) (-((w + 1 : Nat) : Int))) :
    Problem1 := by
  rintro ⟨T, P, hP, hper⟩
  obtain ⟨t, k, w, htN, ⟨q, rfl⟩, hblack, hW, hd⟩ := h (P * (T + 1)) (Nat.mul_pos hP (Nat.succ_pos T))
  have hle : 1 * (T + 1) ≤ P * (T + 1) := Nat.mul_le_mul_right (T + 1) hP
  have hT : T ≤ t := by omega
  apply hd
  apply no_fork_of_centers t (t + k * (P * (T + 1))) (P * (T + 1) * q)
  · intro i _
    show center (t + i) = center (t + k * (P * (T + 1)) + i)
    have hm : k * (P * (T + 1)) = (k * (T + 1)) * P := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [show t + k * (P * (T + 1)) + i = (t + i) + (k * (T + 1)) * P by omega,
      center_add_mul hper (t + i) (by omega)]
  · show center (t + P * (T + 1) * q) = true
    have hm : P * (T + 1) * q = ((T + 1) * q) * P := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [show t + P * (T + 1) * q = t + ((T + 1) * q) * P by omega, center_add_mul hper t hT]
    exact hblack
  · exact hW

end Rule30SamePhaseFork
end Ruliology.CellularAutomata
