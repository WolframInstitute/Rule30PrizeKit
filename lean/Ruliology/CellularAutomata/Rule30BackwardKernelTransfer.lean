module

public import Ruliology.CellularAutomata.Rule30KernelLineTransfer

/-!
# Rule 30: a finite kernel of the diagram bounds the number of backward rows by their period

`Rule30DiagramAutomaticity` leaves open whether the space-time diagram of the single black cell,
`diagram t j = cell t (t - j) = R j t`, is automatic in a base `2^v`, and says what that needs of
the right diagonals `R j`. This module says what it needs of the rows continued backwards in time;
it is the counterpart for these rows of `Rule30LeftKernelTransfer`, which treats the left diagonals.
The right diagonal `R j` has the period `2^j` from time `0`, so it extends to negative times:
`back r j` is its value at time `-r`, that is `R j (c * 2^n - r)` for every `n ≥ j` and `c` with
`r ≤ c * 2^n` (`back_eq`). So `back 0` is `1000…`, `back 1` is `1111…`, `back 2` is `100100…`, and
rule 30 takes `back (r + 1)` to `back r`.

* `backward_rows_distinct`: if `back r` and `back s` agree from some depth on, then `r = s`.
* `backward_row_periodic`: `back r` has the eventual period `3 * 2^r`.
* `backward_transfer`: if a list of at most `k` functions contains the `b`-kernel of the diagram
  (`b ≥ 1`), and `back 0, …, back (l - 1)` have the eventual period `q * b^e` (`q ≥ 1`), then
  `l ≤ 2^(q k) * b^e`. For `q = 3` the factor is `8^k`.
* `linear_count_of_finiteKernel`: so a finite `b`-kernel gives for each `q ≥ 1` one constant `C`
  with `l ≤ C * b^e` whenever `back 0, …, back (l - 1)` have the eventual period `q * b^e`.
* `not_finiteKernel_two_pow_of_backward_periods`,
  `not_isAutomatic2D_two_pow_of_backward_periods`: if for every `C` there are `l` and `Q > 0` with
  `C * Q < l` such that `back 0, …, back (l - 1)` have the common eventual period `Q`, then the
  diagram has no finite kernel in any base `2^v`, `v ≥ 1`, and is not `2^v`-automatic.

**Proof.** Rule 30 preserves eventual equality of rows. So if `back r` and `back (r + d)`, `d ≥ 1`,
agree eventually, then `back d` is eventually white like `back 0`, and hence so is `back 1`, which
is black (`Rule30RightPeriods.last_one`). For the transfer, let `M = b^e`. In the transpose of the
diagram, as far as any given depth, `back i` is the line of slope `0` at the height `M * 2^K - i`
for large `K` (`back_eq`). The `l` rows are distinct at infinity, so
`Rule30KernelLineTransfer.line_transfer` bounds their number. For the periods: of the shifts of
`back (r + 1)` by `0`, `p` and `2 p`, where `p` is a period of `back r`, two agree from any white
cell of the settled part of `back r` on; if it has none, `back (r + 1)` has the eventual period `3`.
For the corollaries, `Rule30KernelLineTransfer.linear_of_pow` passes from the periods `3 * (2^v)^e`
to any common period.

**Scope.** This does not prove that the diagram is not 2-automatic; it reduces that to a statement
about the periods of the backward rows, which is open. Nothing is claimed about the center column.
The exact rule for when the period of a predecessor tail doubles is
`Rule30PreimagePeriodExact.inv_period_doubling_iff`; it is not needed here.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30BackwardKernelTransfer

set_option autoImplicit false

open Rule30Diagonals Rule30LeftReset Rule30LeftUnbounded Rule30DiagramAutomaticity
open Rule30RightPeriods (per_R_periodic last_one R_init)
open Rule30KernelLineTransfer (line_transfer linear_of_pow)

/-! ### The backward rows -/

/-- The backward row `r`: the right diagonal `R j`, which has the period `2^j`, at time `-r`. -/
def back (r j : Nat) : Bool := R j (2 ^ (r + j) - r)

private theorem lt_two_pow_add (r j : Nat) : r < 2 ^ (r + j) :=
  Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := r)) (Nat.pow_le_pow_right (by decide) (by omega))

/-- **`back r j` is the diagram at every time `c * 2^n - r` with `n ≥ j`.** -/
theorem back_eq {r j n c : Nat} (hn : j ≤ n) (hr : r ≤ c * 2 ^ n) :
    back r j = diagram (c * 2 ^ n - r) j := by
  have h1 : c * 2 ^ n = c * 2 ^ (n - j) * 2 ^ j := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hn]
  have h2 : 2 ^ (r + j) = 2 ^ r * 2 ^ j := Nat.pow_add 2 r j
  have h3 := lt_two_pow_add r j
  have e1 := (per_R_periodic j).mul (c * 2 ^ (n - j)) (2 ^ (r + j) - r)
  have e2 := (per_R_periodic j).mul (2 ^ r) (c * 2 ^ n - r)
  rw [← h1] at e1
  rw [← h2] at e2
  show R j (2 ^ (r + j) - r) = R j (c * 2 ^ n - r)
  rw [← e1, ← e2]
  congr 1
  omega

/-- Rule 30 takes the backward row `r + 1` to the backward row `r`. -/
private theorem back_step (r j : Nat) :
    back r (j + 2) = xor (back (r + 1) (j + 2)) (back (r + 1) (j + 1) || back (r + 1) j) := by
  have h := lt_two_pow_add (r + 1) (j + 2)
  rw [← Nat.one_mul (2 ^ _)] at h
  rw [back_eq (r := r) (j := j + 2) (n := r + 1 + (j + 2)) (c := 1) (by omega) (by omega),
    back_eq (r := r + 1) (j := j + 2) (n := r + 1 + (j + 2)) (c := 1) (by omega) (by omega),
    back_eq (r := r + 1) (j := j + 1) (n := r + 1 + (j + 2)) (c := 1) (by omega) (by omega),
    back_eq (r := r + 1) (j := j) (n := r + 1 + (j + 2)) (c := 1) (by omega) (by omega),
    show 1 * 2 ^ (r + 1 + (j + 2)) - r = 1 * 2 ^ (r + 1 + (j + 2)) - (r + 1) + 1 by omega]
  exact R_step j _

private theorem back_zero {j : Nat} (hj : 1 ≤ j) : back 0 j = false := by
  have h := (per_R_periodic j).at_mul 1
  rw [Nat.mul_one, R_init hj] at h
  show R j (2 ^ (0 + j) - 0) = false
  rwa [Nat.zero_add]

private theorem back_one (j : Nat) : back 1 j = true :=
  last_one j (1 + j) ((per_R_periodic j).pow_mono (by omega))

/-! ### The backward rows are pairwise distinct -/

/-- **The backward rows are pairwise distinct**, even up to finitely many cells. -/
theorem backward_rows_distinct {r s : Nat} (h : ∃ T, ∀ j, T ≤ j → back r j = back s j) :
    r = s := by
  -- rows that agree eventually have images that agree eventually
  have down : ∀ r a b, (∃ T, ∀ j, T ≤ j → back (a + r) j = back (b + r) j) →
      ∃ T, ∀ j, T ≤ j → back a j = back b j := by
    intro r
    induction r with
    | zero => exact fun _ _ h => h
    | succ r ih =>
      rintro a b ⟨T, hT⟩
      refine ih a b ⟨T + 2, fun j hj => ?_⟩
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      rw [back_step (a + r), back_step (b + r)]
      simp only [← Nat.add_assoc] at hT
      rw [hT (i + 2) (by omega), hT (i + 1) (by omega), hT i (by omega)]
  -- no backward row but the first is eventually white
  have white : ∀ d, ¬ ∃ T, ∀ j, T ≤ j → back (d + 1) j = false := by
    intro d
    induction d with
    | zero =>
      rintro ⟨T, hT⟩
      exact absurd (hT T (Nat.le_refl T)) (by rw [back_one]; decide)
    | succ d ih =>
      rintro ⟨T, hT⟩
      refine ih ⟨T + 2, fun j hj => ?_⟩
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      rw [back_step, hT (i + 2) (by omega), hT (i + 1) (by omega), hT i (by omega)]
      rfl
  have key : ∀ r d, ¬ ∃ T, ∀ j, T ≤ j → back r j = back (r + (d + 1)) j := by
    rintro r d ⟨T, hT⟩
    obtain ⟨T', hT'⟩ := down r 0 (d + 1) ⟨T, fun j hj => by
      rw [Nat.zero_add, Nat.add_comm (d + 1) r]; exact hT j hj⟩
    exact white d ⟨T' + 1, fun j hj => by rw [← hT' j (by omega), back_zero (by omega)]⟩
  rcases Nat.lt_trichotomy r s with hrs | hrs | hrs
  · obtain ⟨d, rfl⟩ : ∃ d, s = r + (d + 1) := ⟨s - r - 1, by omega⟩
    exact absurd h (key r d)
  · exact hrs
  · obtain ⟨d, rfl⟩ : ∃ d, r = s + (d + 1) := ⟨r - s - 1, by omega⟩
    obtain ⟨T, hT⟩ := h
    exact absurd ⟨T, fun j hj => (hT j hj).symm⟩ (key s d)

/-! ### The backward rows are eventually periodic -/

/-- Two predecessors of the tail `x` that agree at a white cell of `x` agree from there on. The
lemma for whole rows, `Rule30InverseSpatialPeriod.white_determines_left`, does not apply, because
it assumes that the two images are equal in every cell, and here they agree only from depth `J + 2`
on. -/
private theorem agree_of_white {x a b : Nat → Bool} {J : Nat}
    (ha : ∀ j, J ≤ j → x (j + 2) = xor (a (j + 2)) (a (j + 1) || a j))
    (hb : ∀ j, J ≤ j → x (j + 2) = xor (b (j + 2)) (b (j + 1) || b j))
    (h0 : x (J + 2) = false) (h : a (J + 2) = b (J + 2)) :
    ∀ j, J + 2 ≤ j → a j = b j := by
  have two : ∀ n, a (J + 2 + n) = b (J + 2 + n) ∧ a (J + 2 + n + 1) = b (J + 2 + n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨h, ?_⟩
      have a1 := ha J (Nat.le_refl J)
      have b1 := hb J (Nat.le_refl J)
      have a2 := ha (J + 1) (by omega)
      have b2 := hb (J + 1) (by omega)
      show a (J + 1 + 2) = b (J + 1 + 2)
      rw [show J + 1 + 1 = J + 2 by omega] at a2 b2
      rw [a2] at b2
      rw [h0] at a1 b1
      revert a1 b1 b2 h
      cases a (J + 1 + 2) <;> cases b (J + 1 + 2) <;> cases a (J + 2) <;> cases b (J + 2) <;>
        cases a (J + 1) <;> cases b (J + 1) <;> simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have a1 := ha (J + 2 + n) (by omega)
      have b1 := hb (J + 2 + n) (by omega)
      rw [a1, ih.1, ih.2] at b1
      show a (J + 2 + n + 2) = b (J + 2 + n + 2)
      revert b1
      cases a (J + 2 + n + 2) <;> cases b (J + 2 + n + 2) <;>
        cases (b (J + 2 + n + 1) || b (J + 2 + n)) <;> simp
  intro j hj
  have := (two (j - (J + 2))).1
  rwa [show J + 2 + (j - (J + 2)) = j by omega] at this

/-- A predecessor `z` of a tail `x` with a period `p` divisible by `3` has the period `2 p`.
`Rule30PreimagePeriodLift.mixed_periodic_tail` does not apply, because it assumes that the tail
contains both a white and a black cell, and here `x` may be all black, as `back 1` is. -/
private theorem evPer_pred {x z : Nat → Bool} {p : Nat} (h3 : 3 ∣ p) (hx : EvPer x p)
    (hz : ∀ j, x (j + 2) = xor (z (j + 2)) (z (j + 1) || z j)) : EvPer z (2 * p) := by
  obtain ⟨T, hT⟩ := hx
  by_cases hw : ∃ J, T ≤ J ∧ x (J + 2) = false
  · obtain ⟨J, hJ, h0⟩ := hw
    have h1 : ∀ j, J ≤ j → x (j + 2) = xor (z (j + 2 + p)) (z (j + 1 + p) || z (j + p)) := by
      intro j hj
      rw [← hT (j + 2) (by omega), show j + 2 + p = j + p + 2 by omega, hz (j + p),
        show j + 1 + p = j + p + 1 by omega]
    have h2 : ∀ j, J ≤ j →
        x (j + 2) = xor (z (j + 2 + 2 * p)) (z (j + 1 + 2 * p) || z (j + 2 * p)) := by
      intro j hj
      rw [← periodic_two hT (j + 2) (by omega), show j + 2 + 2 * p = j + 2 * p + 2 by omega,
        hz (j + 2 * p), show j + 1 + 2 * p = j + 2 * p + 1 by omega]
    have c01 := agree_of_white (a := z) (b := fun j => z (j + p)) (fun j _ => hz j) h1 h0
    have c02 := agree_of_white (a := z) (b := fun j => z (j + 2 * p)) (fun j _ => hz j) h2 h0
    have c12 := agree_of_white (a := fun j => z (j + p)) (b := fun j => z (j + 2 * p)) h1 h2 h0
    by_cases e01 : z (J + 2) = z (J + 2 + p)
    · exact EvPer.two ⟨J + 2, fun j hj => (c01 e01 j hj).symm⟩
    by_cases e02 : z (J + 2) = z (J + 2 + 2 * p)
    · exact ⟨J + 2, fun j hj => (c02 e02 j hj).symm⟩
    have e12 : z (J + 2 + p) = z (J + 2 + 2 * p) := by
      revert e01 e02
      cases z (J + 2) <;> cases z (J + 2 + p) <;> cases z (J + 2 + 2 * p) <;> simp
    refine EvPer.two ⟨J + 2 + p, fun j hj => ?_⟩
    have h := c12 e12 (j - p) (by omega)
    simp only [show j - p + p = j by omega, show j - p + 2 * p = j + p by omega] at h
    exact h.symm
  · have hb : ∀ j, T ≤ j → true = xor (z (j + 2)) (z (j + 1) || z j) := by
      intro j hj
      rw [← hz j]
      cases h : x (j + 2)
      · exact absurd ⟨j, hj, h⟩ hw
      · rfl
    refine EvPer.of_dvd (L := 3) ⟨T + 1, fun j hj => ?_⟩ (Nat.dvd_trans h3 (Nat.dvd_mul_left p 2))
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have a1 := hb i (by omega)
    have a2 := hb (i + 1) (by omega)
    have a3 := hb (i + 2) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at a1 a2 a3 ⊢
    revert a1 a2 a3
    cases z i <;> cases z (i + 1) <;> cases z (i + 2) <;> cases z (i + 3) <;>
      cases z (i + 4) <;> simp

/-- **The backward row `r` has the eventual period `3 * 2^r`.** -/
theorem backward_row_periodic : ∀ r, EvPer (back r) (3 * 2 ^ r)
  | 0 => ⟨1, fun j hj => by rw [back_zero hj, back_zero (by omega)]⟩
  | r + 1 => by
    have h := evPer_pred (Nat.dvd_mul_right 3 (2 ^ r)) (backward_row_periodic r) (back_step r)
    rwa [show 2 * (3 * 2 ^ r) = 3 * 2 ^ (r + 1) by rw [Nat.pow_succ]; omega] at h

/-! ### The transfer -/

/-- **Backward transfer.** If a list of at most `k` functions contains the `b`-kernel of the
diagram (`hL` is the property of the list in `FiniteKernel b diagram`) and the backward rows
`back 0, …, back (l - 1)` have the eventual period `q * b^e`, then `l ≤ 2^(q k) * b^e`. -/
theorem backward_transfer {b q k e l : Nat} (hb : 0 < b) (hq : 0 < q)
    {L : List (Nat → Nat → Bool)} (hk : L.length ≤ k)
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, diagram (b ^ e * m + r) (b ^ e * n + s) = g m n)
    (hP : ∀ i, i < l → EvPer (back i) (q * b ^ e)) : l ≤ 2 ^ (q * k) * b ^ e := by
  have hM : 0 < b ^ e := Nat.pow_pos hb
  -- the kernel of the transpose
  have hL' : ∀ r s, r < b ^ e → s < b ^ e → ∃ g ∈ L.map fun g m n => g n m,
      ∀ m n, diagram (b ^ e * n + s) (b ^ e * m + r) = g m n := fun r s hr hs => by
    obtain ⟨g, hg, h⟩ := hL e s r hs hr
    exact ⟨_, List.mem_map_of_mem hg, fun m n => h n m⟩
  let K : Nat → Nat := fun T => b ^ e * T + q * b ^ e + l
  have h := line_transfer (a := fun j t => diagram t j) (p := 0) (k := k) (W := 1)
    (S := fun i _ => back i) hM hq (by decide) (by rwa [List.length_map]) hL'
    (fun T => ⟨T, fun i => b ^ e * 2 ^ K T - i, Nat.le_refl T, fun i w r hi hw hr => by
      have h1 : K T < 2 ^ K T := Nat.lt_two_pow_self
      have h2 := Nat.le_mul_of_pos_left (2 ^ K T) hM
      have h3 : K T = b ^ e * T + q * b ^ e + l := rfl
      show back i _ = diagram (b ^ e * 2 ^ K T - i + w + 0 * r) _
      rw [back_eq (n := K T) (c := b ^ e) (by omega) (by omega)]
      congr 1
      omega⟩)
    (fun i _ hi _ => hP i hi)
    (fun i j _ _ ⟨T, hT⟩ => backward_rows_distinct ⟨T, fun t ht => hT 0 t (by decide) ht⟩)
  simpa using h

/-- **A finite kernel makes the number of backward rows at most linear in their period**: for each
`q ≥ 1` one `C` gives `l ≤ C * b^e` whenever `back 0, …, back (l - 1)` have the eventual period
`q * b^e`. -/
theorem linear_count_of_finiteKernel {b q : Nat} (hb : 0 < b) (hq : 0 < q)
    (h : FiniteKernel b diagram) :
    ∃ C, ∀ e l, (∀ i, i < l → EvPer (back i) (q * b ^ e)) → l ≤ C * b ^ e := by
  obtain ⟨L, hL⟩ := h
  exact ⟨2 ^ (q * L.length), fun _ _ hP => backward_transfer hb hq (Nat.le_refl _) hL hP⟩

/-! ### Bases that are powers of two -/

/-- **Sublinear backward periods exclude a finite kernel in every base `2^v`.** The hypothesis
`h`, common eventual periods of `back 0, …, back (l - 1)` that are `o(l)` along a subsequence, is
open. -/
theorem not_finiteKernel_two_pow_of_backward_periods
    (h : ∀ C, ∃ l Q, 0 < Q ∧ (∀ i, i < l → EvPer (back i) Q) ∧ C * Q < l) {v : Nat}
    (hv : 1 ≤ v) : ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨C, hC⟩ :=
    linear_count_of_finiteKernel (q := 3) (Nat.two_pow_pos v) (by decide) hK
  obtain ⟨l, Q, hQ, hP, hl⟩ := h (C * 2 ^ v)
  exact absurd (linear_of_pow hv backward_row_periodic hC hQ hP) (Nat.not_le.2 hl)

/-- Under the same open hypothesis the diagram is not `2^v`-automatic. -/
theorem not_isAutomatic2D_two_pow_of_backward_periods
    (h : ∀ C, ∃ l Q, 0 < Q ∧ (∀ i, i < l → EvPer (back i) Q) ∧ C * Q < l) {v : Nat}
    (hv : 1 ≤ v) : ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_backward_periods h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

end Rule30BackwardKernelTransfer
end Ruliology.CellularAutomata
