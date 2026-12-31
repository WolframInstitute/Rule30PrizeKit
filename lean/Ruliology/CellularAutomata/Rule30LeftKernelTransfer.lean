module

public import Ruliology.CellularAutomata.Rule30KernelLineTransfer

/-!
# Rule 30: a finite kernel of the diagram bounds the depth by the period of the left diagonals

`Rule30DiagramAutomaticity` leaves open whether the space-time diagram of the single black cell,
`diagram t j = cell t (t - j)`, is automatic in a base `2^v`, and says what that needs of the right
diagonals. This module says what it needs of the left diagonals `D i t = cell t (i - t)`
(`Rule30Diagonals.D`).

* `left_transfer`: if a list of at most `k` functions contains the `b`-kernel of the diagram
  (`b ≥ 1`), and the left diagonals `D 0, …, D (l + 1)` have the eventual period `b^e`, then
  `l + 1 ≤ 2^(3k) * b^e`.
* `linear_depth_of_finiteKernel`: so a finite `b`-kernel gives one constant `C` with
  `l + 1 ≤ C * b^e` whenever `D 0, …, D (l + 1)` have the eventual period `b^e`.
* `not_finiteKernel_two_pow_of_left_periods`, `not_isAutomatic2D_two_pow_of_left_periods`: if for
  every `C` there are `l` and `Q > 0` with `C * Q < l` such that `D 0, …, D l` have the common
  eventual period `Q`, then the diagram has no finite kernel in any base `2^v`, `v ≥ 1`, and is not
  `2^v`-automatic.
* `left_pairs_distinct`: if the pairs `(D i, D (i + 1))` and `(D j, D (j + 1))` agree from some time
  on, then `i = j`. This is a corollary of `Rule30LeftUnbounded.Sig_inj`, which proves it for one
  period window of diagonals with a common period; all that is added is that `D_periodic` always
  supplies such a period, so the statement needs none.

**Proof.** As `D i t = diagram t (2t - i)`, the left diagonals are parallel lines of slope `2` in
the diagram, and `D i` is the line next to `D (i + 1)`. The `l + 1` pairs `(D (i + 1), D i)` are
distinct at infinity (`left_pairs_distinct`), so `Rule30KernelLineTransfer.line_transfer` bounds
their number. For the corollaries, `D i` has the eventual period `2^i`
(`Rule30Diagonals.D_periodic`), and `Rule30KernelLineTransfer.linear_of_pow` passes from the periods
`(2^v)^e` to any common period.

**Scope.** This does not prove that the diagram is not 2-automatic; it reduces that to a statement
about the periods of the left diagonals, which is open. Nothing is claimed about the center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30LeftKernelTransfer

set_option autoImplicit false

open Rule30Diagonals Rule30LeftReset Rule30LeftUnbounded Rule30DiagramAutomaticity
open Rule30KernelLineTransfer (line_transfer linear_of_pow D_eq_diagram)

/-! ### Pairs of adjacent left diagonals -/

/-- **Pairs of adjacent left diagonals are pairwise distinct**, even up to finitely many times:
`Rule30LeftUnbounded.Sig_inj` with the common period that `D_periodic` gives. -/
theorem left_pairs_distinct {i j : Nat}
    (h : ∃ T, ∀ t, T ≤ t → D i t = D j t ∧ D (i + 1) t = D (j + 1) t) : i = j := by
  have key : ∀ i j, i < j →
      ¬ ∃ T, ∀ t, T ≤ t → D i t = D j t ∧ D (i + 1) t = D (j + 1) t := by
    rintro i j hij ⟨T, hT⟩
    obtain ⟨S, hS, hper⟩ := common_threshold (Q := 2 ^ (j + 1)) (j + 1)
      (fun k hk => EvPer.of_dvd (D_periodic k) (Nat.pow_dvd_pow 2 hk))
    have e : ∀ f g : Nat → Bool, (∀ t, T ≤ t → f t = g t) →
        win f (2 ^ (j + 1)) (S + T) = win g (2 ^ (j + 1)) (S + T) := fun f g hfg =>
      funext fun r => by simp only [win, hfg (S + T + r) (by omega)]
    exact Sig_inj (m := j) (S := S + T) (Nat.two_pow_pos (j + 1)) (by omega)
      (fun k hk t ht => hper k hk t (by omega)) (i + 2) (j + 2) (by omega) (by omega)
      (Prod.ext (e (D i) (D j) fun t ht => (hT t ht).1)
        (e (D (i + 1)) (D (j + 1)) fun t ht => (hT t ht).2))
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key i j hij)
  · exact hij
  · obtain ⟨T, hT⟩ := h
    exact absurd ⟨T, fun t ht => ⟨(hT t ht).1.symm, (hT t ht).2.symm⟩⟩ (key j i hij)

/-! ### The transfer -/

/-- **Left transfer.** If a list of at most `k` functions contains the `b`-kernel of the diagram
(`hL` is the property of the list in `FiniteKernel b diagram`) and the left diagonals
`D 0, …, D (l + 1)` have the eventual period `b^e`, then `l + 1 ≤ 2^(3k) * b^e`. -/
theorem left_transfer {b k e l : Nat} (hb : 0 < b) {L : List (Nat → Nat → Bool)}
    (hk : L.length ≤ k)
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, diagram (b ^ e * m + r) (b ^ e * n + s) = g m n)
    (hP : ∀ i, i ≤ l + 1 → EvPer (D i) (b ^ e)) : l + 1 ≤ 2 ^ (3 * k) * b ^ e := by
  have hM : 0 < b ^ e := Nat.pow_pos hb
  -- the bundle `i` is `D (i + 1)` and, next to it, `D i`
  have h := line_transfer (p := 2) (q := 1) (l := l + 1) (W := 2) (S := fun i w => D (i + 1 - w))
    hM (by decide) (by decide) hk (hL e)
    (fun T => ⟨T + l + 1, fun i => 2 * (b ^ e * (T + l + 1)) - (i + 1), by omega,
      fun i w r hi hw _ => by
        have := Nat.le_mul_of_pos_left (T + l + 1) hM
        show D (i + 1 - w) _ = diagram _ (2 * (b ^ e * (T + l + 1)) - (i + 1) + w + 2 * r)
        rw [D_eq_diagram (by omega)]
        congr 1
        omega⟩)
    (fun i w hi _ => by rw [Nat.one_mul]; exact hP (i + 1 - w) (by omega))
    (fun i j _ _ ⟨T, hT⟩ => left_pairs_distinct
      ⟨T, fun t ht => ⟨hT 1 t (by decide) ht, hT 0 t (by decide) ht⟩⟩)
  simpa using h

/-- **A finite kernel makes the depth at most linear in the period**: one `C` gives
`l + 1 ≤ C * b^e` whenever `D 0, …, D (l + 1)` have the eventual period `b^e`. -/
theorem linear_depth_of_finiteKernel {b : Nat} (hb : 0 < b) (h : FiniteKernel b diagram) :
    ∃ C, ∀ e l, (∀ i, i ≤ l + 1 → EvPer (D i) (b ^ e)) → l + 1 ≤ C * b ^ e := by
  obtain ⟨L, hL⟩ := h
  exact ⟨2 ^ (3 * L.length), fun _ _ hP => left_transfer hb (Nat.le_refl _) hL hP⟩

/-! ### Bases that are powers of two -/

/-- `Rule30RightPeriods.PerF.gcd` for eventual periods: `Rule30KernelLineTransfer.evPer_gcd`. -/
theorem evPer_gcd {f : Nat → Bool} {p q : Nat} (hp : EvPer f p) (hq : EvPer f q) :
    EvPer f (Nat.gcd p q) := Rule30KernelLineTransfer.evPer_gcd hp hq

/-- **Sublinear left periods exclude a finite kernel in every base `2^v`.** The hypothesis `h`,
common eventual periods of `D 0, …, D l` that are `o(l)` along a subsequence, is open. -/
theorem not_finiteKernel_two_pow_of_left_periods
    (h : ∀ C, ∃ l Q, 0 < Q ∧ (∀ i, i ≤ l → EvPer (D i) Q) ∧ C * Q < l) {v : Nat} (hv : 1 ≤ v) :
    ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨C, hC⟩ := linear_depth_of_finiteKernel (Nat.two_pow_pos v) hK
  obtain ⟨l, Q, hQ, hP, hl⟩ := h ((C + 1) * 2 ^ v)
  have := linear_of_pow (s := D) (q := 1) (C := C + 1) (l := l + 1) hv
    (fun i => by rw [Nat.one_mul]; exact D_periodic i)
    (fun e l hl => by
      have h1 := hC e (l - 2)
      have h2 : 0 < (2 ^ v) ^ e := Nat.pow_pos (Nat.two_pow_pos v)
      rw [Nat.add_mul]
      by_cases h3 : 2 ≤ l
      · have := h1 fun i hi => by have := hl i (by omega); rwa [Nat.one_mul] at this
        omega
      · omega)
    hQ (fun i hi => hP i (by omega))
  omega

/-- Under the same open hypothesis the diagram is not `2^v`-automatic. -/
theorem not_isAutomatic2D_two_pow_of_left_periods
    (h : ∀ C, ∃ l Q, 0 < Q ∧ (∀ i, i ≤ l → EvPer (D i) Q) ∧ C * Q < l) {v : Nat} (hv : 1 ≤ v) :
    ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_left_periods h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

end Rule30LeftKernelTransfer
end Ruliology.CellularAutomata
