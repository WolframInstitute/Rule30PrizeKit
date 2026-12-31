module

public import Ruliology.CellularAutomata.Rule30LeftKernelTransfer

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
is black (`Rule30RightPeriods.last_one`). For the transfer put `M = b^e` and write `i = M m - u`
with `u < M`. For `s < M` the value `back i (M n + s)` is `diagram (M (2^K - m) + u) (M n + s)` for
large `K`, hence `g (2^K - m) n` for a kernel element `g` that depends only on `u` and `s`. On
`q` consecutive `n`, past the depth at which the rows have settled, these are `q k` bits.
They and `u` determine the row from there on, and the `l` rows are distinct, which gives the bound
by `Rule30LeftUnbounded.pigeonhole`. For the periods: of the shifts of `back (r + 1)` by `0`, `p`
and `2 p`, where `p` is a period of `back r`, two agree from any white cell of the settled part of
`back r` on; if it has none, `back (r + 1)` has the eventual period `3`. For the corollary, a
common period `Q` of the rows can be replaced by its greatest common divisor with `3 * 2^l`, which
divides `3 * 2^N` for a `2^N ≤ Q`, and `N` is rounded up to a multiple of `v`.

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
open Rule30LeftKernelTransfer (evPer_gcd)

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

private theorem common_depth {Q : Nat} : ∀ l, (∀ i, i < l → EvPer (back i) Q) →
    ∃ T, ∀ i, i < l → ∀ j, T ≤ j → back i (j + Q) = back i j
  | 0, _ => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | l + 1, h => by
    obtain ⟨T, hT⟩ := common_depth l fun i hi => h i (by omega)
    obtain ⟨T', hT'⟩ := h l (by omega)
    refine ⟨T + T', fun i hi j hj => ?_⟩
    by_cases hil : i = l
    · subst hil; exact hT' j (by omega)
    · exact hT i (by omega) j (by omega)

/-- The `y`-th bit read from the list in row `t`: entry `y / q` at column `n + y % q`. -/
private def bits (L : List (Nat → Nat → Bool)) (q n t y : Nat) : Bool :=
  L.getD (y / q) (fun _ _ => false) t (n + y % q)

/-- The backward row `i = M m - u` at column `s` of block `n + c` is one of `q |L|` bits of the
row `2^K - m` of the kernel, whose place `y` does not depend on `m`. -/
private theorem read_block {M K n q u s c : Nat} {L : List (Nat → Nat → Bool)}
    (hL : ∀ r s, r < M → s < M → ∃ g ∈ L, ∀ m n, diagram (M * m + r) (M * n + s) = g m n)
    (hu : u < M) (hs : s < M) (hc : c < q) (hK : M * (n + c) + s ≤ K) :
    ∃ y, y < q * L.length ∧ ∀ i m, i + u = M * m → m ≤ 2 ^ K →
      back i (M * (n + c) + s) = bits L q n (2 ^ K - m) y := by
  obtain ⟨g, hg, hgg⟩ := hL u s hu hs
  obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.1 hg
  refine ⟨q * x + c, ?_, fun i m him hm => ?_⟩
  · have h := Nat.mul_le_mul_left q (show x + 1 ≤ L.length from hx)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  · have h1 := Nat.mul_le_mul_left M hm
    have h2 : M * 2 ^ K - i = M * (2 ^ K - m) + u := by
      rw [Nat.mul_sub]
      omega
    rw [back_eq (n := K) (c := M) hK (by omega), h2, hgg]
    unfold bits
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
      Option.getD_some]

private theorem transfer_block {M q l : Nat} {L : List (Nat → Nat → Bool)} (hM : 0 < M)
    (hq : 0 < q)
    (hL : ∀ r s, r < M → s < M → ∃ g ∈ L, ∀ m n, diagram (M * m + r) (M * n + s) = g m n)
    (hP : ∀ i, i < l → EvPer (back i) (q * M)) : l ≤ 2 ^ (q * L.length) * M := by
  obtain ⟨n, hT⟩ := common_depth l hP
  have hMn : n ≤ M * n := Nat.le_mul_of_pos_left n hM
  have hqM : 0 < q * M := Nat.mul_pos hq hM
  -- from the first period after `M n` to all greater depths
  have ext : ∀ i, i < l → ∀ j, M * n ≤ j →
      back i j = back i (M * n + (j - M * n) % (q * M)) := by
    intro i hi j hj
    have e1 := Nat.div_add_mod (j - M * n) (q * M)
    rw [Nat.mul_comm] at e1
    have e2 := periodic_iter (hT i hi) ((j - M * n) / (q * M))
      (M * n + (j - M * n) % (q * M)) (by omega)
    rw [← e2]
    congr 1
    omega
  -- `i = M m - u`, rounding `i / M` up
  let m : Nat → Nat := fun i => (i + (M - 1)) / M
  let u : Nat → Nat := fun i => M * m i - i
  have split : ∀ i, i + u i = M * m i ∧ u i < M := by
    intro i
    have e1 : M * m i + (i + (M - 1)) % M = i + (M - 1) := Nat.div_add_mod _ M
    have e2 := Nat.mod_lt (i + (M - 1)) hM
    show i + (M * m i - i) = M * m i ∧ M * m i - i < M
    omega
  obtain ⟨K, hK⟩ : ∃ K, K = M * (n + q) + l + M := ⟨_, rfl⟩
  have hm : ∀ i, i < l → m i ≤ 2 ^ K := by
    intro i hi
    have h1 : m i ≤ i + (M - 1) := Nat.div_le_self _ _
    have h2 := Nat.lt_two_pow_self (n := K)
    omega
  -- the code of a row: `u` and the `q |L|` bits
  let cd : Nat → Nat := fun i => code (bits L q n (2 ^ K - m i)) (q * L.length)
  refine pigeonhole (2 ^ (q * L.length) * M) l (fun i => M * cd i + u i) ?_ ?_
  · intro i _
    have h1 : cd i + 1 ≤ 2 ^ (q * L.length) := code_lt _ _
    have h2 := Nat.mul_le_mul_left M h1
    have h3 := (split i).2
    rw [Nat.mul_add, Nat.mul_one] at h2
    rw [Nat.mul_comm (2 ^ (q * L.length)) M]
    show M * cd i + u i < _
    omega
  · intro i i' hi hi' h
    have h : M * cd i + u i = M * cd i' + u i' := h
    have hu : u i = u i' := by
      have h := congrArg (· % M) h
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (split i).2, Nat.mod_eq_of_lt (split i').2] using h
    have hcd : cd i = cd i' := Nat.eq_of_mul_eq_mul_left hM (by omega)
    have hbits := code_inj _ _ _ hcd
    refine backward_rows_distinct ⟨M * n, fun j hj => ?_⟩
    rw [ext i hi j hj, ext i' hi' j hj]
    have h1 := Nat.mod_lt (j - M * n) hqM
    generalize (j - M * n) % (q * M) = w at h1
    have h2 := Nat.div_add_mod w M
    have h3 := Nat.mod_lt w hM
    have h4 : w / M < q := (Nat.div_lt_iff_lt_mul hM).2 h1
    have h5 := Nat.mul_le_mul_left M (show n + (w / M + 1) ≤ n + q by omega)
    have h6 : M * n + w = M * (n + w / M) + w % M := by rw [Nat.mul_add]; omega
    rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one] at h5
    obtain ⟨y, hy, hr⟩ := read_block (K := K) (n := n) hL (split i).2 h3 h4 (by omega)
    rw [h6, hr i (m i) (split i).1 (hm i hi),
      hr i' (m i') (by rw [hu]; exact (split i').1) (hm i' hi')]
    exact hbits y hy

/-- **Backward transfer.** If a list of at most `k` functions contains the `b`-kernel of the
diagram (`hL` is the property of the list in `FiniteKernel b diagram`) and the backward rows
`back 0, …, back (l - 1)` have the eventual period `q * b^e`, then `l ≤ 2^(q k) * b^e`. -/
theorem backward_transfer {b q k e l : Nat} (hb : 0 < b) (hq : 0 < q)
    {L : List (Nat → Nat → Bool)} (hk : L.length ≤ k)
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, diagram (b ^ e * m + r) (b ^ e * n + s) = g m n)
    (hP : ∀ i, i < l → EvPer (back i) (q * b ^ e)) : l ≤ 2 ^ (q * k) * b ^ e :=
  Nat.le_trans (transfer_block (Nat.pow_pos hb) hq (hL e) hP)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left q hk)))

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
  obtain ⟨N, _, hN⟩ := Rule30DiagonalRuns.dvd_two_pow l _ (Nat.gcd_dvd_right Q (2 ^ l))
  have hle : 2 ^ N ≤ Q := hN ▸ Nat.gcd_le_left _ hQ
  -- the period `gcd Q (3 * 2^l)` divides `3 * 2^N`
  have hd : Nat.gcd Q (3 * 2 ^ l) ∣ 3 * 2 ^ N := by
    rw [← hN, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left Q 3))
      (Nat.gcd_dvd_right _ _)
  -- the exponent `N` rounded up to a multiple of `v`
  obtain ⟨e, he1, he2⟩ : ∃ e, N ≤ v * e ∧ v * e ≤ N + v := by
    have h1 := Nat.div_add_mod N v
    have h2 := Nat.mod_lt N hv
    exact ⟨N / v + 1, by rw [Nat.mul_add]; omega, by rw [Nat.mul_add]; omega⟩
  have hper : ∀ i, i < l → EvPer (back i) (3 * (2 ^ v) ^ e) := by
    intro i hi
    have h2 : EvPer (back i) (3 * 2 ^ l) := EvPer.of_dvd (backward_row_periodic i)
      (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (Nat.le_of_lt hi)))
    rw [← Nat.pow_mul]
    exact EvPer.of_dvd (EvPer.of_dvd (evPer_gcd (hP i hi) h2) hd)
      (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 he1))
  have h5 := hC e l hper
  have h4 : (2 ^ v) ^ e ≤ 2 ^ v * Q := by
    rw [← Nat.pow_mul]
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide) he2) ?_
    rw [Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hle
  have h6 := Nat.mul_le_mul_left C h4
  rw [← Nat.mul_assoc] at h6
  omega

/-- Under the same open hypothesis the diagram is not `2^v`-automatic. -/
theorem not_isAutomatic2D_two_pow_of_backward_periods
    (h : ∀ C, ∃ l Q, 0 < Q ∧ (∀ i, i < l → EvPer (back i) Q) ∧ C * Q < l) {v : Nat}
    (hv : 1 ≤ v) : ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_backward_periods h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

end Rule30BackwardKernelTransfer
end Ruliology.CellularAutomata
