module

public import Ruliology.CellularAutomata.Rule30LeftKernelTransfer

/-!
# Rule 30: a finite kernel of the diagram leaves no long gaps between white left diagonals

`Rule30DiagramAutomaticity` leaves open whether the space-time diagram of the single black cell,
`diagram t j = cell t (t - j)`, is automatic in a base `2^v`. This module says what it needs of the
eventually white left diagonals (`EvWhite (D w)` in `Rule30LeftReset`, where
`D i t = cell t (i - t)`).

* `white_in_window_of_finiteKernel`: a finite `b`-kernel of the diagram, `b ≥ 2`, gives one constant
  `C` such that `m ≤ C * (n + 1)` whenever `n < m` and no left diagonal strictly between `D n` and
  `D m` is eventually white. So each interval `(n, C (n + 1)]` contains the index of an eventually
  white left diagonal.
* `not_finiteKernel_two_pow_of_white_gaps`, `not_isAutomatic2D_two_pow_of_white_gaps`: if for every
  `C` there are `n < m` with `C * (n + 1) < m` and no eventually white left diagonal strictly
  between, then the diagram has no finite kernel in any base `2^v`, `v ≥ 1`, and is not
  `2^v`-automatic.

Without a finite kernel, `Rule30LeftUnbounded.D_next_white_explicit_bound` gives an eventually white
`D j` with `n < j ≤ 2^(2 * 2^(whiteCount n))`.

**Proof.** Only the bases `b = 2^v` need an argument (`Rule30DiagramAutomaticity.not_finiteKernel`).
Take a power `b^e` with `n + 1 < b^e ≤ 2 b (n + 1)`. By
`Rule30KernelLineTransfer.left_evPer_of_finiteKernel` the left diagonals `D 0, …, D (n + 1)` have
the eventual period `b^e * 2^E`, where `E` does not depend on `n`. If `D i` and `D (i + 1)` have it
and `D (i + 1)` is not eventually white, then `D (i + 2)` has it too
(`Rule30LeftReset.D_evper_or_evwhite`), so it passes on to `D m`. By
`Rule30LeftKernelTransfer.not_finiteKernel_two_pow_of_left_periods` a finite kernel bounds `m` by a
constant times this period.

**Scope.** This does not prove that the diagram is not `2^v`-automatic. It is a corollary of the
bounds on the periods of the left diagonals from both sides, in `Rule30KernelLineTransfer` and
`Rule30LeftKernelTransfer`; the hypothesis on the gaps is open. The eventually white left diagonals
through `D 87866` are `D 2`, `D 7`, `D 28`, `D 399`, `D 53207`, `D 58286` and `D 87866`
(`Rule30SeedLeftSide`, not used here); finitely many indices do not decide the hypothesis. Nothing
is claimed about the center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30WhiteDiagonalGaps

set_option autoImplicit false

open Rule30Diagonals Rule30LeftReset Rule30DiagramAutomaticity
open Rule30KernelLineTransfer (left_evPer_of_finiteKernel exists_pow_ge)
open Rule30LeftKernelTransfer (not_finiteKernel_two_pow_of_left_periods)

/-- **A common period of `D 0, …, D (n + 1)` lasts up to the next eventually white left diagonal**,
that diagonal included. The form with no eventually white left diagonal beyond `N` at all is
`Rule30LeftReset.D_evper_bounded_of_finite_white`. -/
private theorem evPer_of_no_white {n m Q : Nat} (h0 : ∀ i, i ≤ n + 1 → EvPer (D i) Q)
    (hno : ∀ w, n < w → w < m → ¬ EvWhite (D w)) : ∀ i, i ≤ m → EvPer (D i) Q := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h : i ≤ n + 1
    · exact h0 i h
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      exact (D_evper_or_evwhite (ih j (by omega) (by omega))
        (ih (j + 1) (by omega) (by omega))).resolve_right (hno (j + 1) (by omega) (by omega))

/-- **A finite kernel puts an eventually white left diagonal in every interval of bounded ratio**:
one `C` gives `m ≤ C * (n + 1)` whenever no left diagonal strictly between `D n` and `D m` is
eventually white. -/
theorem white_in_window_of_finiteKernel {b : Nat} (hb : 2 ≤ b) (h : FiniteKernel b diagram) :
    ∃ C, ∀ n m, n < m → (∀ w, n < w → w < m → ¬ EvWhite (D w)) → m ≤ C * (n + 1) := by
  -- the base is `2^v`, `v ≥ 1`
  obtain ⟨v, rfl⟩ : ∃ v, b = 2 ^ v := Classical.byContradiction fun hv =>
    not_finiteKernel (by omega) (fun v hbv => hv ⟨v, hbv⟩) h
  have hv : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · exact absurd hb (by decide)
    · exact hv
  obtain ⟨E, hE⟩ := left_evPer_of_finiteKernel (Nat.two_pow_pos v) h
  -- the depth is at most `C` times a common period
  obtain ⟨C, hC⟩ : ∃ C, ∀ l Q, 0 < Q → (∀ i, i ≤ l → EvPer (D i) Q) → l ≤ C * Q :=
    Classical.byContradiction fun hC => not_finiteKernel_two_pow_of_left_periods
      (fun C => Classical.byContradiction fun hl => hC ⟨C, fun l Q hQ hP =>
        Nat.le_of_not_lt fun hlt => hl ⟨l, Q, hQ, hP, hlt⟩⟩) hv h
  refine ⟨C * (2 ^ v * 2 * 2 ^ E), fun n m _ hno => ?_⟩
  -- a power of the base between `n + 2` and `2 * 2^v * (n + 1)`
  obtain ⟨e, he1, he2⟩ := exists_pow_ge hv (Nat.log2 (n + 1) + 1)
  have hpos : 0 < (2 ^ v) ^ e := Nat.pow_pos (Nat.two_pow_pos v)
  have hlt : n + 1 < (2 ^ v) ^ e := Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.le_of_dvd hpos he1)
  have hle : (2 ^ v) ^ e ≤ 2 ^ v * 2 * (n + 1) := by
    refine Nat.le_trans he2 ?_
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ Nat.log2 (n + 1)), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  refine Nat.le_trans (hC m _ (Nat.mul_pos hpos (Nat.two_pow_pos E))
    (evPer_of_no_white (fun i hi => hE e i (by omega)) hno)) ?_
  rw [Nat.mul_assoc C, Nat.mul_right_comm (2 ^ v * 2)]
  exact Nat.mul_le_mul_left C (Nat.mul_le_mul_right (2 ^ E) hle)

/-- **Gaps of unbounded ratio between the eventually white left diagonals exclude a finite kernel in
every base `2^v`.** The hypothesis `hgap` is open. -/
theorem not_finiteKernel_two_pow_of_white_gaps
    (hgap : ∀ C, ∃ n m, n < m ∧ (∀ w, n < w → w < m → ¬ EvWhite (D w)) ∧ C * (n + 1) < m)
    {v : Nat} (hv : 1 ≤ v) : ¬ FiniteKernel (2 ^ v) diagram := by
  intro h
  obtain ⟨C, hC⟩ := white_in_window_of_finiteKernel (two_le_two_pow hv) h
  obtain ⟨n, m, hnm, hno, hlt⟩ := hgap C
  exact absurd (hC n m hnm hno) (Nat.not_le.2 hlt)

/-- Under the same open hypothesis the diagram is not `2^v`-automatic. -/
theorem not_isAutomatic2D_two_pow_of_white_gaps
    (hgap : ∀ C, ∃ n m, n < m ∧ (∀ w, n < w → w < m → ¬ EvWhite (D w)) ∧ C * (n + 1) < m)
    {v : Nat} (hv : 1 ≤ v) : ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_white_gaps hgap hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

end Rule30WhiteDiagonalGaps
end Ruliology.CellularAutomata
