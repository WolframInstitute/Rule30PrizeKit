module

public import Ruliology.CellularAutomata.Rule30NoGroupCover
public import Ruliology.CellularAutomata.Rule30WhiteDiagonalGaps
public import Ruliology.CellularAutomata.Rule30KernelPeriodRecurrence

/-!
# Rule 30: a finite kernel gives the doubling depths one linear recurrence, and a ceiling

`Rule30DiagramAutomaticity` leaves open whether the space-time diagram of the single black cell,
`diagram t j = cell t (t - j)`, is automatic in a base `2^v`. It shows that a finite `2^v`-kernel
bounds the doubling depths `d n` (`Rule30ConeCube.d`, the depth of the first black cell left of the
right edge of row `2^n`) from below, `2^k ≤ d (k + E)`, and the kit bounds them from above by the
light cone, `d n ≤ 2^(n+1)` (`Rule30ConeCube.d_bounds`). This module shows what else a finite
`2^v`-kernel, `v ≥ 1`, needs of `d` and of the left diagonals `D u t = cell t (u - t)`
(`Rule30Diagonals.D`). Write `B = 2^v`, and let the list `L` contain the `B`-kernel of the diagram.

* `doubling_recurrence_of_finiteKernel`, `doubling_recurrence_of_isAutomatic2D`: **a finite
  `2^v`-kernel of the diagram gives `P ≥ 1` and `N` such that, for every `n ≥ N`,
  `d (n + 2 P) + 2^P d n = (2^P + 1) d (n + P)` and `d n < d (n + P)`.** So on each residue class
  modulo `P` the depths have the closed form `d (n0 + j P) = α 2^(j P) + β` with rational `α > 0`
  and `β`, for all large `j`. This is an instance of
  `Rule30KernelPeriodRecurrence.recurrence_of_finiteKernel`.
* `lt_d_iff`: `d n` is the number of right diagonals `R 0, R 1, …` up to the first one without the
  eventual period `2^n`.
* `not_finiteKernel_two_pow_of_recurrence`, `not_isAutomatic2D_two_pow_of_recurrence`: so the
  diagram has no finite kernel in any base `2^v`, `v ≥ 1`, and is not `2^v`-automatic, if for all
  `P ≥ 1` and `N` some `n ≥ N` has `d (n + 2 P) + 2^P d n ≠ (2^P + 1) d (n + P)` or
  `d (n + P) ≤ d n`.
* `recurrence_hyp_of_d_hyp`: the hypothesis of
  `Rule30DiagramAutomaticity.not_finiteKernel_two_pow_of_d` (for every `E` some `d (k + E)` is less
  than `2^k`) implies the hypothesis of `not_finiteKernel_two_pow_of_recurrence`, so this criterion
  contains that one.
* `left_period_of_kernel`, `left_period_of_finiteKernel`: **if `u ≤ B^n`, then
  `D u (t + B^(n + 3 |L|)) = D u t` for every `t ≥ B^(n + 3 |L|)`.** The left diagonal `D u` has
  the period `P = B^(n + 3 |L|)` from the time `P` on, and both are linear in `u`.
* `black_of_evBlack`, `depth_le_of_evBlack`: so a left diagonal `D w`, `w ≤ B^e0`, that is black
  from some time on is black at every positive multiple of `B^n`, `n ≥ e0 + 3 |L|`, and then
  `d (v n) + w ≤ 2 B^n`.
* `ceiling_of_finiteKernel`, `ceiling_of_isAutomatic2D`: **a finite `2^v`-kernel of the diagram
  gives one `K` such that `d n + 2^(n-K) < 2^(n+1)` for every `n ≥ K`.**
* `not_per_below_cone_of_finiteKernel`: the same for the periods: for every `n ≥ K` there is a
  depth `j` with `j + 2^(n-K) < 2^(n+1)` whose right diagonal `R j` does not have the period `2^n`.

So a finite `2^v`-kernel needs `2^(n-E) ≤ d n ≤ 2^(n+1) - 2^(n-K)` for all large `n`; the lower
bound is `Rule30DiagramAutomaticity.two_pow_le_d_of_finiteKernel_two_pow`. It also needs
`d (n0 + j P) = α 2^(j P) + β` on each residue class modulo `P`. The computed values
`d 0, …, d 19` are `1, 3, 4, 6, 7, 9, 15, 16, 24, 25, 27, 29, 34, 36, 37, 39, 41, 43, 48, 49`.
They grow by less than `3` per step on average, far below any `2^(n - E)` with a small `E`. So the
hypothesis of `Rule30DiagramAutomaticity.not_finiteKernel_two_pow_of_d`, and with it the hypothesis
of the criterion here, looks true. No proof of it is known.

`scales_repeat` and `periodic_of_scales` are the two steps of `left_period_of_kernel` for any
two-dimensional sequence `a` and any base `b ≥ 2`: with the `b`-kernel of `a` in `L`, the sequence
`t ↦ a t (2 t - u)` is periodic with the period `b^(n + 3 |L|)` from the time `b^(n + 3 |L|)` on, as
soon as `u ≤ b^n` and the sequence has an eventual period that divides a power of `b`.

**Proof.** The right diagonals `(j, t) ↦ R j t` are the transpose of the diagram, so they have a
finite `2^v`-kernel too (`Rule30KernelPeriodRecurrence.finiteKernel_right`). By `lt_d_iff` the
depths `d n` are their counts of rows with the eventual period `2^n`, and
`Rule30KernelPeriodRecurrence.recurrence_of_finiteKernel` gives the recurrence and
`d n < d (n + P)`. With both, `d` grows by at least `2^(j P)` from `n + j P` to `n + (j + 1) P`
(`growth_of_recurrence`), which gives `recurrence_hyp_of_d_hyp`.

For the left diagonals, as `D u t = diagram t (2 t - u)`, for `u ≤ b^e` and any `r` the function
`m ↦ a t (2 t - u)`, `t = b^e m + (r mod b^e)`, `m ≥ 1`, is a kernel element at the scale `b^e`
read on one of the lines `(m, 2 m - 1 + c)`, `c ≤ 2` (`line_eq_kernel`, `kernel_on_line`). Among
the scales `n, …, n + 3 |L|` two, `i < j`, give the same element and the same `c`
(`Rule30NoGroupCover.pigeon_le`, `scales_repeat`). The function at the scale `j` is the function at
the scale `i` read at `b^(j-i) m + q`, so `g m = f (b^i m + (r mod b^i))` satisfies
`g m = g (b^p m + q)` with `p = j - i ≥ 1`. Iterating, `g m = g (b^(p s) m + Q_s)` with `Q_s`
independent of `m`; the arguments for two values of `m` differ by a multiple of `b^(p s)`, so for large `s` an eventual
period of `f` gives `g m = g m'` (`const_of_self_similar`). Hence `f` is constant on each residue
class modulo `b^(n + 3 |L|)` from that time on (`periodic_of_scales`). The left diagonal `D u` has
the eventual period `2^u` (`Rule30Diagonals.D_periodic`), which gives `left_period_of_kernel`. A
diagonal `D w` that is black from some time on is then black at the time `B^N`, and the cell
`(B^N, 2 B^N - w)` is black, so `d ≤ 2 B^N - w`. By
`Rule30WhiteDiagonalGaps.white_in_window_of_finiteKernel` and
`Rule30LeftUnbounded.D_black_after_white` a finite kernel gives such a `w` in each interval
`(x + 2, C (x + 1) + 2]` (`evBlack_in_window`), so one with `B^(N-K) < w ≤ B^(N - 3 |L|)`
(`black_window_of_finiteKernel`); the rows `2^n` with `v ∤ n` are the multiples
`B^(n / v) * 2^(n mod v)`.

**Scope.** This does not prove that the diagram is not `2^v`-automatic, and it proves neither the
recurrence, the linear time nor `d n + 2^(n-K) < 2^(n+1)` without the finite kernel. The
hypothesis of `not_finiteKernel_two_pow_of_recurrence` is open, and nothing here proves it. The
closed form is stated only as the recurrence, and `α`, `β` are not computed. That a finite kernel
makes the eventual periods of the left diagonals linear is
`Rule30KernelLineTransfer.left_evPer_of_finiteKernel`; what is added here is the time from which
the period holds. The ceiling bounds `d` from the side opposite to
`Rule30DiagramAutomaticity.two_pow_le_d_of_finiteKernel_two_pow`. No criterion is stated from it,
because its hypothesis is not expected to hold: the computed values of `d n` are far below
`2^(n+1)`. Nothing is claimed about the center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30KernelDepthCeiling

set_option autoImplicit false

open Rule30Diagonals Rule30RightPeriods Rule30LeftUnbounded Rule30DiagramAutomaticity
open Rule30LeftReset (EvPer)
open Rule30KernelLineTransfer (D_eq_diagram)
open Rule30KernelPeriodRecurrence (finiteKernel_right recurrence_of_finiteKernel)

/-! ### A kernel on the lines `j = 2 t - u` -/

/-- For `u ≤ b^e` and `m ≥ 1` the value of `a` at `(t, 2 t - u)`, `t = b^e m + r`, is the value at
`(m, 2 m - 1 + c)` of the kernel element with the residues `(r, s)` at the scale `b^e`, where
`c b^e + s = 2 r + b^e - u` and `s < b^e`. -/
theorem line_eq_kernel {b : Nat} (a : Nat → Nat → Bool) {e m u r : Nat} (hm : 1 ≤ m)
    (hue : u ≤ b ^ e) :
    a (b ^ e * m + r) (2 * (b ^ e * m + r) - u) =
      a (b ^ e * m + r)
        (b ^ e * (2 * m - 1 + (2 * r + b ^ e - u) / b ^ e) + (2 * r + b ^ e - u) % b ^ e) := by
  have e1 : 2 * m - 1 + 1 = 2 * m := by omega
  have hc : b ^ e * (2 * m - 1) + b ^ e = 2 * (b ^ e * m) := by
    calc b ^ e * (2 * m - 1) + b ^ e = b ^ e * (2 * m - 1 + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
      _ = b ^ e * (2 * m) := by rw [e1]
      _ = 2 * (b ^ e * m) := Nat.mul_left_comm _ _ _
  have hd := Nat.div_add_mod (2 * r + b ^ e - u) (b ^ e)
  have key : 2 * (b ^ e * m + r) - u =
      b ^ e * (2 * m - 1 + (2 * r + b ^ e - u) / b ^ e) + (2 * r + b ^ e - u) % b ^ e := by
    rw [Nat.mul_add (b ^ e) (2 * m - 1)]
    omega
  rw [key]

/-- If the list `L` contains the `b`-kernel of `a` (`hL` is the property of the list in
`FiniteKernel b a`) and `u ≤ b^e`, then for every `r` the function `m ↦ a t (2 t - u)`,
`t = b^e m + (r mod b^e)`, `m ≥ 1`, is an element of `L` read on the line `(m, 2 m - 1 + c)` for
some `c ≤ 2`. -/
theorem kernel_on_line {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n)
    {u e : Nat} (hue : u ≤ b ^ e) (r : Nat) :
    ∃ xc : Fin L.length × Nat, xc.2 ≤ 2 ∧ ∀ m, 1 ≤ m →
      a (b ^ e * m + r % b ^ e) (2 * (b ^ e * m + r % b ^ e) - u) =
        L.get xc.1 m (2 * m - 1 + xc.2) := by
  have hX : 0 < b ^ e := Nat.pow_pos hb
  have hρ : r % b ^ e < b ^ e := Nat.mod_lt _ hX
  obtain ⟨g, hg, hgs⟩ := hL e (r % b ^ e) ((2 * (r % b ^ e) + b ^ e - u) % b ^ e) hρ
    (Nat.mod_lt _ hX)
  obtain ⟨x, hx⟩ := List.mem_iff_get.1 hg
  have hc2 : (2 * (r % b ^ e) + b ^ e - u) / b ^ e ≤ 2 := by
    have h3 : (2 * (r % b ^ e) + b ^ e - u) / b ^ e < 3 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have key : ∀ m, 1 ≤ m →
      a (b ^ e * m + r % b ^ e) (2 * (b ^ e * m + r % b ^ e) - u) =
        L.get x m (2 * m - 1 + (2 * (r % b ^ e) + b ^ e - u) / b ^ e) := by
    intro m hm
    rw [line_eq_kernel a hm hue, hx]
    exact hgs m _
  exact ⟨(x, (2 * (r % b ^ e) + b ^ e - u) / b ^ e), hc2, key⟩

/-- **Two scales repeat.** If the list `L` contains the `b`-kernel of `a` and `u ≤ b^n`, then for
every `r` two of the scales `n, …, n + 3 |L|` give the same values on the line:
`a t (2 t - u)` at `t = b^i m + (r mod b^i)` and at `t = b^j m + (r mod b^j)`, for all `m ≥ 1`. -/
theorem scales_repeat {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n)
    {u n : Nat} (hue : u ≤ b ^ n) (r : Nat) :
    ∃ i j, n ≤ i ∧ i < j ∧ j ≤ n + 3 * L.length ∧ ∀ m, 1 ≤ m →
      a (b ^ i * m + r % b ^ i) (2 * (b ^ i * m + r % b ^ i) - u) =
        a (b ^ j * m + r % b ^ j) (2 * (b ^ j * m + r % b ^ j) - u) := by
  have hue' : ∀ i, u ≤ b ^ (n + i) := fun i =>
    Nat.le_trans hue (Nat.pow_le_pow_right hb (Nat.le_add_right _ i))
  have H := fun i => kernel_on_line hb hL (hue' i) r
  obtain ⟨i, j, hij, hjk, he⟩ := Rule30NoGroupCover.pigeon_le (List.range (3 * L.length))
    (fun i => 3 * (Classical.choose (H i)).1.val + (Classical.choose (H i)).2)
    (fun i => by
      have h1 := (Classical.choose (H i)).1.isLt
      have h2 := (Classical.choose_spec (H i)).1
      have h3 : 3 * (Classical.choose (H i)).1.val + (Classical.choose (H i)).2 <
          3 * L.length := by omega
      exact List.mem_range.2 h3)
  rw [List.length_range] at hjk
  have h2i := (Classical.choose_spec (H i)).1
  have h2j := (Classical.choose_spec (H j)).1
  have he' : 3 * (Classical.choose (H i)).1.val + (Classical.choose (H i)).2 =
      3 * (Classical.choose (H j)).1.val + (Classical.choose (H j)).2 := he
  have hxc : Classical.choose (H i) = Classical.choose (H j) :=
    Prod.ext (Fin.ext (by omega)) (by omega)
  have hi := (Classical.choose_spec (H i)).2
  have hj := (Classical.choose_spec (H j)).2
  refine ⟨n + i, n + j, by omega, by omega, by omega, fun m hm => ?_⟩
  rw [hi m hm, hj m hm, hxc]

/-! ### From two equal scales to a period from a linear time -/

/-- If `A P` is a multiple `Q c` of `Q`, the argument at `m + 1` is the argument at `1` plus a
multiple of `Q`. -/
theorem split_multiple (A P m Qs ρ Q c : Nat) (h : A * P = Q * c) :
    A * (P * (m + 1) + Qs) + ρ = A * (P + Qs) + ρ + Q * (c * m) := by
  rw [← Nat.mul_assoc Q c m, ← h, Nat.mul_succ, Nat.mul_add, Nat.mul_add, Nat.mul_add,
    Nat.mul_assoc]
  omega

/-- One more step `m ↦ b^p m + q` after `s` steps. -/
theorem scale_step (b p s m Qs q : Nat) :
    b ^ p * (b ^ (p * s) * m + Qs) + q = b ^ (p * (s + 1)) * m + (b ^ p * Qs + q) := by
  rw [Nat.mul_succ p s, Nat.pow_add b (p * s) p, Nat.mul_add (b ^ p) (b ^ (p * s) * m) Qs,
    ← Nat.mul_assoc (b ^ p) (b ^ (p * s)) m, Nat.mul_comm (b ^ p) (b ^ (p * s))]
  omega

/-- If `g m = f (b^i m + ρ)` satisfies `g m = g (b^p m + q)` for all `m ≥ 1`, with `p ≥ 1` and
`b ≥ 2`, and `f` has an eventual period that divides a power of `b`, then `g` is constant on
`m ≥ 1`. -/
theorem const_of_self_similar {b : Nat} (hb : 2 ≤ b) {f : Nat → Bool} {i p q ρ Q T N : Nat}
    (hp : 1 ≤ p)
    (hrep : ∀ m, 1 ≤ m → f (b ^ i * m + ρ) = f (b ^ i * (b ^ p * m + q) + ρ))
    (hper : ∀ t, T ≤ t → f (t + Q) = f t) (hQ : Q ∣ b ^ N) :
    ∃ y, ∀ m, 1 ≤ m → f (b ^ i * m + ρ) = y := by
  have hb0 : 0 < b := by omega
  have iter : ∀ s, ∃ Qs, ∀ m, 1 ≤ m →
      f (b ^ i * m + ρ) = f (b ^ i * (b ^ (p * s) * m + Qs) + ρ) := by
    intro s
    induction s with
    | zero =>
      exact ⟨0, fun m _ => by rw [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.add_zero]⟩
    | succ s ih =>
      obtain ⟨Qs, hQs⟩ := ih
      refine ⟨b ^ p * Qs + q, fun m hm => ?_⟩
      have hpos : 1 ≤ b ^ (p * s) * m + Qs := by
        have : 0 < b ^ (p * s) * m := Nat.mul_pos (Nat.pow_pos hb0) hm
        omega
      rw [hQs m hm, hrep _ hpos, scale_step b p s m Qs q]
  obtain ⟨Qs, hQs⟩ := iter (T + N)
  have h1 : T + N ≤ p * (T + N) := Nat.le_mul_of_pos_left (T + N) hp
  obtain ⟨c, hc⟩ : Q ∣ b ^ i * b ^ (p * (T + N)) :=
    Nat.dvd_trans hQ (Nat.dvd_trans (Nat.pow_dvd_pow b (by omega)) (Nat.dvd_mul_left _ _))
  have h2 : p * (T + N) < 2 ^ (p * (T + N)) := Nat.lt_pow_self (by decide)
  have h3 : 2 ^ (p * (T + N)) ≤ b ^ (p * (T + N)) := Nat.pow_le_pow_left hb _
  have h4 : b ^ (p * (T + N)) + Qs ≤ b ^ i * (b ^ (p * (T + N)) + Qs) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos hb0)
  refine ⟨f (b ^ i * (b ^ (p * (T + N)) + Qs) + ρ), fun m hm => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [hQs (m' + 1) hm, split_multiple (b ^ i) (b ^ (p * (T + N))) m' Qs ρ Q c hc]
  rw [Nat.mul_comm Q (c * m')]
  exact Rule30Jen.periodic_mul hper (c * m') _ (by omega)

/-- **A period from a linear time.** Let `f` have an eventual period that divides a power of
`b ≥ 2`. If for every `r` two scales `i < j ≤ N1` give the same values
`f (b^i m + (r mod b^i)) = f (b^j m + (r mod b^j))` for all `m ≥ 1`, then `f` has the period
`b^N1` from the time `b^N1` on. -/
theorem periodic_of_scales {b : Nat} (hb : 2 ≤ b) {f : Nat → Bool} {N1 Q T N : Nat}
    (hper : ∀ t, T ≤ t → f (t + Q) = f t) (hQ : Q ∣ b ^ N)
    (hsc : ∀ r, ∃ i j, i < j ∧ j ≤ N1 ∧
      ∀ m, 1 ≤ m → f (b ^ i * m + r % b ^ i) = f (b ^ j * m + r % b ^ j)) :
    ∀ t, b ^ N1 ≤ t → f (t + b ^ N1) = f t := by
  intro t ht
  have hb0 : 0 < b := by omega
  have hpos : 0 < b ^ N1 := Nat.pow_pos hb0
  obtain ⟨M, r, hM, rfl⟩ : ∃ M r, 1 ≤ M ∧ t = b ^ N1 * M + r :=
    ⟨t / b ^ N1, t % b ^ N1, Nat.div_pos ht hpos, (Nat.div_add_mod t (b ^ N1)).symm⟩
  obtain ⟨i, j, hij, hjN, hrep⟩ := hsc r
  have hsplit : ∀ e, i ≤ e → ∀ ρ m,
      b ^ e * m + ρ = b ^ i * (b ^ (e - i) * m + ρ / b ^ i) + ρ % b ^ i := by
    intro e he ρ m
    calc b ^ e * m + ρ = b ^ i * b ^ (e - i) * m + ρ := by
          rw [← Nat.pow_add, show i + (e - i) = e by omega]
      _ = b ^ i * (b ^ (e - i) * m) + (b ^ i * (ρ / b ^ i) + ρ % b ^ i) := by
          rw [Nat.mul_assoc, Nat.div_add_mod ρ (b ^ i)]
      _ = b ^ i * (b ^ (e - i) * m + ρ / b ^ i) + ρ % b ^ i := by
          rw [Nat.mul_add]
          omega
  have hmod : r % b ^ j % b ^ i = r % b ^ i :=
    Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow b (Nat.le_of_lt hij))
  have hrep' : ∀ m, 1 ≤ m → f (b ^ i * m + r % b ^ i) =
      f (b ^ i * (b ^ (j - i) * m + r % b ^ j / b ^ i) + r % b ^ i) := by
    intro m hm
    have h := hsplit j (Nat.le_of_lt hij) (r % b ^ j) m
    rw [hmod] at h
    rw [← h]
    exact hrep m hm
  obtain ⟨y, hy⟩ := const_of_self_similar hb (p := j - i) (by omega) hrep' hper hQ
  have e_t : b ^ N1 * M + r + b ^ N1 = b ^ N1 * (M + 1) + r := by
    rw [Nat.mul_succ]
    omega
  have hp1 : ∀ m, 1 ≤ m → 1 ≤ b ^ (N1 - i) * m + r / b ^ i := by
    intro m hm
    exact Nat.le_trans (Nat.mul_pos (Nat.pow_pos hb0) hm) (Nat.le_add_right _ _)
  rw [e_t, hsplit N1 (by omega) r (M + 1), hsplit N1 (by omega) r M,
    hy _ (hp1 (M + 1) (by omega)), hy _ (hp1 M hM)]

/-! ### The left diagonals -/

/-- **A finite kernel makes each left diagonal periodic from a linear time.** If the list `L`
contains the `2^v`-kernel of the diagram, `v ≥ 1`, and `u ≤ B^n` with `B = 2^v`, then the left
diagonal `D u` has the period `B^(n + 3 |L|)` from the time `B^(n + 3 |L|)` on. -/
theorem left_period_of_kernel {v : Nat} (hv : 1 ≤ v) {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < (2 ^ v) ^ e → s < (2 ^ v) ^ e →
      ∃ g ∈ L, ∀ m n, diagram ((2 ^ v) ^ e * m + r) ((2 ^ v) ^ e * n + s) = g m n)
    {u n : Nat} (hue : u ≤ (2 ^ v) ^ n) :
    ∀ t, (2 ^ v) ^ (n + 3 * L.length) ≤ t →
      D u (t + (2 ^ v) ^ (n + 3 * L.length)) = D u t := by
  have hB : 0 < 2 ^ v := Nat.two_pow_pos v
  obtain ⟨T, hT⟩ := D_periodic u
  have hQ : 2 ^ u ∣ (2 ^ v) ^ u := by
    rw [← Nat.pow_mul]
    exact Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_left u hv)
  refine periodic_of_scales (f := D u) (N1 := n + 3 * L.length) (two_le_two_pow hv) hT hQ
    fun r => ?_
  obtain ⟨i, j, hni, hij, hj, hrep⟩ := scales_repeat hB hL hue r
  have hle : ∀ e, n ≤ e → ∀ m, 1 ≤ m → u ≤ 2 * ((2 ^ v) ^ e * m + r % (2 ^ v) ^ e) := by
    intro e he m hm
    have h1 : (2 ^ v) ^ n ≤ (2 ^ v) ^ e := Nat.pow_le_pow_right hB he
    have h2 : (2 ^ v) ^ e ≤ (2 ^ v) ^ e * m := Nat.le_mul_of_pos_right _ hm
    have h3 : ∀ x y : Nat, x ≤ 2 * (x + y) := fun x y => by omega
    exact Nat.le_trans hue (Nat.le_trans h1 (Nat.le_trans h2 (h3 _ _)))
  refine ⟨i, j, hij, hj, fun m hm => ?_⟩
  rw [D_eq_diagram (hle i hni m hm), D_eq_diagram (hle j (by omega) m hm)]
  exact hrep m hm

/-- The same for a finite `2^v`-kernel, with one `k` for all the diagonals. -/
theorem left_period_of_finiteKernel {v : Nat} (hv : 1 ≤ v) (h : FiniteKernel (2 ^ v) diagram) :
    ∃ k, ∀ u n t, u ≤ (2 ^ v) ^ n → (2 ^ v) ^ (n + k) ≤ t →
      D u (t + (2 ^ v) ^ (n + k)) = D u t := by
  obtain ⟨L, hL⟩ := h
  exact ⟨3 * L.length, fun _ _ t hue ht => left_period_of_kernel hv hL hue t ht⟩

/-- So `D u`, `u ≤ B^n`, is constant on the positive multiples of `B^(n + 3 |L|)`. -/
theorem left_const_on_multiples {v : Nat} (hv : 1 ≤ v) {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < (2 ^ v) ^ e → s < (2 ^ v) ^ e →
      ∃ g ∈ L, ∀ m n, diagram ((2 ^ v) ^ e * m + r) ((2 ^ v) ^ e * n + s) = g m n)
    {u n : Nat} (hue : u ≤ (2 ^ v) ^ n) :
    ∀ m, 1 ≤ m → D u ((2 ^ v) ^ (n + 3 * L.length) * m) = D u ((2 ^ v) ^ (n + 3 * L.length)) := by
  have key : ∀ m, D u ((2 ^ v) ^ (n + 3 * L.length) * (m + 1)) =
      D u ((2 ^ v) ^ (n + 3 * L.length)) := by
    intro m
    induction m with
    | zero => rw [Nat.zero_add, Nat.mul_one]
    | succ m ih =>
      rw [Nat.mul_succ, left_period_of_kernel hv hL hue ((2 ^ v) ^ (n + 3 * L.length) * (m + 1))
        (Nat.le_mul_of_pos_right _ (by omega))]
      exact ih
  intro m hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact key m'

/-! ### Eventually black left diagonals and the depth of the first black cell -/

/-- A left diagonal `D w`, `w ≤ B^n`, that is black from some time on is black at every positive
multiple of `B^(n + 3 |L|)`, when `L` contains the `B`-kernel of the diagram, `B = 2^v`. -/
theorem black_of_evBlack {v : Nat} (hv : 1 ≤ v) {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < (2 ^ v) ^ e → s < (2 ^ v) ^ e →
      ∃ g ∈ L, ∀ m n, diagram ((2 ^ v) ^ e * m + r) ((2 ^ v) ^ e * n + s) = g m n)
    {w n m : Nat} (hwe : w ≤ (2 ^ v) ^ n) (hbl : ∃ T, ∀ t, T ≤ t → D w t = true)
    (hm : 1 ≤ m) : D w ((2 ^ v) ^ (n + 3 * L.length) * m) = true := by
  obtain ⟨T, hT⟩ := hbl
  have hpos : 0 < (2 ^ v) ^ (n + 3 * L.length) := Nat.pow_pos (Nat.two_pow_pos v)
  rw [left_const_on_multiples hv hL hwe m hm,
    ← left_const_on_multiples hv hL hwe (T + 1) (by omega)]
  exact hT _ (Nat.le_trans (Nat.le_succ T) (Nat.le_mul_of_pos_left (T + 1) hpos))

/-- A black cell of row `2^n` at a depth `i ≥ 1` is at the depth `d n` or deeper. -/
theorem d_le_of_black_row {n i : Nat} (hi : 1 ≤ i) (hb : diagram (2 ^ n) i = true) :
    Rule30ConeCube.d n ≤ i :=
  Nat.not_lt.mp fun hlt => by
    have h := (Rule30ConeCube.d_spec n).2.2 i hi hlt
    rw [Rule30ConeCube.f_eq_R] at h
    have hb' : R i (2 ^ n) = true := hb
    rw [h] at hb'
    exact absurd hb' (by decide)

/-- **An eventually black left diagonal bounds the depth.** If `L` contains the `2^v`-kernel of
the diagram, `v ≥ 1`, and `D w` is black from some time on, `w ≤ B^e0`, `B = 2^v`, then
`d (v n) + w ≤ 2 B^n` for every `n ≥ e0 + 3 |L|`. -/
theorem depth_le_of_evBlack {v : Nat} (hv : 1 ≤ v) {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < (2 ^ v) ^ e → s < (2 ^ v) ^ e →
      ∃ g ∈ L, ∀ m n, diagram ((2 ^ v) ^ e * m + r) ((2 ^ v) ^ e * n + s) = g m n)
    {w e0 n : Nat} (hwe : w ≤ (2 ^ v) ^ e0)
    (hbl : ∃ T, ∀ t, T ≤ t → D w t = true) (hn : e0 + 3 * L.length ≤ n) :
    Rule30ConeCube.d (v * n) + w ≤ 2 * (2 ^ v) ^ n := by
  have hB : 0 < 2 ^ v := Nat.two_pow_pos v
  have e : n - 3 * L.length + 3 * L.length = n := by omega
  have h1 : (2 ^ v) ^ e0 ≤ (2 ^ v) ^ (n - 3 * L.length) := Nat.pow_le_pow_right hB (by omega)
  have h2 : (2 ^ v) ^ (n - 3 * L.length) ≤ (2 ^ v) ^ n :=
    Nat.pow_le_pow_right hB (Nat.sub_le _ _)
  have hpos : 0 < (2 ^ v) ^ n := Nat.pow_pos hB
  have hb := black_of_evBlack hv hL (n := n - 3 * L.length) (m := 1) (Nat.le_trans hwe h1) hbl
    (Nat.le_refl 1)
  rw [e, Nat.mul_one, D_eq_diagram (i := w) (t := (2 ^ v) ^ n) (by omega), ← Nat.pow_mul] at hb
  have hle := d_le_of_black_row (n := v * n) (i := 2 * 2 ^ (v * n) - w)
    (by rw [Nat.pow_mul]; omega) hb
  rw [Nat.pow_mul] at hle
  omega

/-! ### The ceiling -/

/-- A finite `2^v`-kernel puts an eventually black left diagonal in every interval
`(x + 2, C (x + 1) + 2]`: two places after an eventually white one
(`Rule30WhiteDiagonalGaps.white_in_window_of_finiteKernel`,
`Rule30LeftUnbounded.D_black_after_white`). -/
theorem evBlack_in_window {v : Nat} (hv : 1 ≤ v) (h : FiniteKernel (2 ^ v) diagram) :
    ∃ C, ∀ x, ∃ w, x + 2 < w ∧ w ≤ C * (x + 1) + 2 ∧ ∃ T, ∀ t, T ≤ t → D w t = true := by
  obtain ⟨C, hC⟩ :=
    Rule30WhiteDiagonalGaps.white_in_window_of_finiteKernel (two_le_two_pow hv) h
  refine ⟨C + 1, fun n => ?_⟩
  by_cases hw : ∃ w, n < w ∧ w < (C + 1) * (n + 1) + 1 ∧ Rule30LeftReset.EvWhite (D w)
  · obtain ⟨w, h1, h2, hwh⟩ := hw
    exact ⟨w + 2, by omega, by omega, D_black_after_white hwh⟩
  · exfalso
    have h1 : (C + 1) * (n + 1) = C * (n + 1) + (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
    have h2 := hC n ((C + 1) * (n + 1) + 1) (by omega)
      fun w hw1 hw2 hwh => hw ⟨w, hw1, hw2, hwh⟩
    omega

/-- A finite `2^v`-kernel gives one `K` such that for every `N ≥ K` some left diagonal `D w` with
`B^(N-K) < w ≤ B^N`, `B = 2^v`, is black at every positive multiple of `B^N`. -/
theorem black_window_of_finiteKernel {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) :
    ∃ K, ∀ N, K ≤ N → ∃ w, (2 ^ v) ^ (N - K) < w ∧ w ≤ (2 ^ v) ^ N ∧
      ∀ m, 1 ≤ m → D w ((2 ^ v) ^ N * m) = true := by
  obtain ⟨C, hC⟩ := evBlack_in_window hv h
  obtain ⟨L, hL⟩ := h
  have hB : 0 < 2 ^ v := Nat.two_pow_pos v
  refine ⟨3 * L.length + (C + 2), fun N hN => ?_⟩
  have hX : 0 < (2 ^ v) ^ (N - (3 * L.length + (C + 2))) := Nat.pow_pos hB
  obtain ⟨w, hw1, hw2, hbl⟩ := hC ((2 ^ v) ^ (N - (3 * L.length + (C + 2))) - 1)
  rw [show (2 ^ v) ^ (N - (3 * L.length + (C + 2))) - 1 + 1 =
    (2 ^ v) ^ (N - (3 * L.length + (C + 2))) by omega] at hw2
  have h2 : C + 2 < 2 ^ (C + 2) := Nat.lt_pow_self (by decide)
  have h3 : 2 ^ (C + 2) ≤ (2 ^ v) ^ (C + 2) := Nat.pow_le_pow_left (two_le_two_pow hv) _
  have hmul : (C + 2) * (2 ^ v) ^ (N - (3 * L.length + (C + 2))) ≤
      (2 ^ v) ^ (C + 2) * (2 ^ v) ^ (N - (3 * L.length + (C + 2))) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, ← Nat.pow_add,
    show C + 2 + (N - (3 * L.length + (C + 2))) = N - 3 * L.length by omega] at hmul
  have hwe : w ≤ (2 ^ v) ^ (N - 3 * L.length) := by omega
  have hle : (2 ^ v) ^ (N - 3 * L.length) ≤ (2 ^ v) ^ N :=
    Nat.pow_le_pow_right hB (Nat.sub_le _ _)
  have e : N - 3 * L.length + 3 * L.length = N := by omega
  refine ⟨w, by omega, by omega, fun m hm => ?_⟩
  have hb := black_of_evBlack hv hL (n := N - 3 * L.length) hwe hbl hm
  rw [e] at hb
  exact hb

/-- **A finite kernel keeps every doubling depth below the light cone.** A finite `2^v`-kernel of
the diagram, `v ≥ 1`, gives one `K` with `d n + 2^(n-K) < 2^(n+1)` for every `n ≥ K`. The light
cone bound is `d n ≤ 2^(n+1)` (`Rule30ConeCube.d_bounds`). -/
theorem ceiling_of_finiteKernel {v : Nat} (hv : 1 ≤ v) (h : FiniteKernel (2 ^ v) diagram) :
    ∃ K, ∀ n, K ≤ n → Rule30ConeCube.d n + 2 ^ (n - K) < 2 ^ (n + 1) := by
  obtain ⟨K0, hK0⟩ := black_window_of_finiteKernel hv h
  refine ⟨v * (K0 + 1), fun n hn => ?_⟩
  have hdm := Nat.div_add_mod n v
  have hρ := Nat.mod_lt n hv
  have hN : K0 ≤ n / v := by
    have h1 : (K0 + 1) * v ≤ n := by rw [Nat.mul_comm]; exact hn
    have h2 := (Nat.le_div_iff_mul_le hv).2 h1
    omega
  obtain ⟨w, hw1, hw2, hbl⟩ := hK0 (n / v) hN
  have hpow : (2 ^ v) ^ (n / v) * 2 ^ (n % v) = 2 ^ n := by
    rw [← Nat.pow_mul, ← Nat.pow_add, hdm]
  have hb := hbl (2 ^ (n % v)) (Nat.two_pow_pos _)
  rw [hpow] at hb
  have hle1 : (2 ^ v) ^ (n / v) ≤ 2 ^ n := by
    rw [← hpow]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [D_eq_diagram (i := w) (t := 2 ^ n) (by omega)] at hb
  have hd := d_le_of_black_row (n := n) (i := 2 * 2 ^ n - w) (by omega) hb
  have hexp : n - v * (K0 + 1) ≤ v * (n / v - K0) := by
    rw [Nat.mul_sub, Nat.mul_succ]
    omega
  have hlow : 2 ^ (n - v * (K0 + 1)) ≤ (2 ^ v) ^ (n / v - K0) := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hexp
  rw [Nat.pow_succ]
  omega

/-- The same for an automaton in a base `2^v`. -/
theorem ceiling_of_isAutomatic2D {v : Nat} (hv : 1 ≤ v) (h : IsAutomatic2D (2 ^ v) diagram) :
    ∃ K, ∀ n, K ≤ n → Rule30ConeCube.d n + 2 ^ (n - K) < 2 ^ (n + 1) :=
  ceiling_of_finiteKernel hv (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) h)

/-- The same for the periods: with a finite `2^v`-kernel, every `n ≥ K` has a depth `j` with
`j + 2^(n-K) < 2^(n+1)` whose right diagonal `R j` does not have the period `2^n`. -/
theorem not_per_below_cone_of_finiteKernel {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) :
    ∃ K, ∀ n, K ≤ n → ∃ j, j + 2 ^ (n - K) < 2 ^ (n + 1) ∧ ¬ Per j (2 ^ n) := by
  obtain ⟨K, hc⟩ := ceiling_of_finiteKernel hv h
  exact ⟨K, fun n hn => ⟨Rule30ConeCube.d n, hc n hn, Rule30ConeCube.not_per_d n⟩⟩

/-! ### One recurrence for the doubling depths -/

/-- `d n` is the number of right diagonals `R 0, R 1, …` up to the first one without the eventual
period `2^n`. -/
theorem lt_d_iff (n i : Nat) :
    i < Rule30ConeCube.d n ↔ ∀ i', i' ≤ i → EvPer (R i') (2 ^ n) := by
  constructor
  · exact fun hi i' h' => ⟨0, fun t _ => per_mono_le (by omega) (Rule30ConeCube.per_below_d n) t⟩
  · intro h
    refine Nat.lt_of_not_le fun hle => Rule30ConeCube.not_per_d n fun t => ?_
    obtain ⟨T, hT⟩ := h _ hle
    have hp := (per_R_periodic (Rule30ConeCube.d n)).mul T
    have e := hT (t + T * 2 ^ Rule30ConeCube.d n)
      (Nat.le_trans (Nat.le_mul_of_pos_right T (Nat.two_pow_pos _)) (Nat.le_add_left _ _))
    rwa [Nat.add_right_comm, hp, hp] at e

/-- **A finite kernel gives the doubling depths one linear recurrence.** If the diagram has a
finite `2^v`-kernel, `v ≥ 1`, there are `P ≥ 1` and `N` such that for every `n ≥ N`:
`d (n + 2 P) + 2^P d n = (2^P + 1) d (n + P)` and `d n < d (n + P)`. So on each residue class
modulo `P`, `d (n0 + j P) = α 2^(j P) + β` with rational `α > 0` and `β`, for all large `j`. -/
theorem doubling_recurrence_of_finiteKernel {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) :
    ∃ P N, 1 ≤ P ∧ ∀ n, N ≤ n →
      Rule30ConeCube.d (n + 2 * P) + 2 ^ P * Rule30ConeCube.d n =
        (2 ^ P + 1) * Rule30ConeCube.d (n + P) ∧
      Rule30ConeCube.d n < Rule30ConeCube.d (n + P) :=
  recurrence_of_finiteKernel hv (finiteKernel_right h) (q := 1)
    (fun i => by rw [Nat.one_mul]; exact ⟨0, fun t _ => R_periodic i t⟩)
    (fun n i => by rw [Nat.one_mul]; exact lt_d_iff n i)

/-- The same for an automaton in a base `2^v`. -/
theorem doubling_recurrence_of_isAutomatic2D {v : Nat} (hv : 1 ≤ v)
    (h : IsAutomatic2D (2 ^ v) diagram) :
    ∃ P N, 1 ≤ P ∧ ∀ n, N ≤ n →
      Rule30ConeCube.d (n + 2 * P) + 2 ^ P * Rule30ConeCube.d n =
        (2 ^ P + 1) * Rule30ConeCube.d (n + P) ∧
      Rule30ConeCube.d n < Rule30ConeCube.d (n + P) :=
  doubling_recurrence_of_finiteKernel hv (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) h)

/-- **The criterion by the recurrence.** If for all `P ≥ 1` and `N` some `n ≥ N` has
`d (n + 2 P) + 2^P d n ≠ (2^P + 1) d (n + P)` or `d (n + P) ≤ d n`, then the diagram has no finite
kernel in any base `2^v`, `v ≥ 1`. The hypothesis is open. -/
theorem not_finiteKernel_two_pow_of_recurrence
    (h : ∀ P N, 1 ≤ P → ∃ n, N ≤ n ∧
      (Rule30ConeCube.d (n + 2 * P) + 2 ^ P * Rule30ConeCube.d n ≠
          (2 ^ P + 1) * Rule30ConeCube.d (n + P) ∨
        Rule30ConeCube.d (n + P) ≤ Rule30ConeCube.d n))
    {v : Nat} (hv : 1 ≤ v) : ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨P, N, hP, hall⟩ := doubling_recurrence_of_finiteKernel hv hK
  obtain ⟨n, hn, hor⟩ := h P N hP
  obtain ⟨h1, h2⟩ := hall n hn
  rcases hor with h3 | h3
  · exact h3 h1
  · exact absurd h2 (Nat.not_lt.2 h3)

/-- Under the same open hypothesis the diagram is not `2^v`-automatic. -/
theorem not_isAutomatic2D_two_pow_of_recurrence
    (h : ∀ P N, 1 ≤ P → ∃ n, N ≤ n ∧
      (Rule30ConeCube.d (n + 2 * P) + 2 ^ P * Rule30ConeCube.d n ≠
          (2 ^ P + 1) * Rule30ConeCube.d (n + P) ∨
        Rule30ConeCube.d (n + P) ≤ Rule30ConeCube.d n))
    {v : Nat} (hv : 1 ≤ v) : ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_recurrence h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

/-- With the recurrence and `D n < D (n + P)` from `N` on, `D` grows by at least `2^(j P)` from
`n + j P` to `n + j P + P`. -/
theorem growth_of_recurrence {D : Nat → Nat} {P N : Nat}
    (h : ∀ n, N ≤ n → D (n + 2 * P) + 2 ^ P * D n = (2 ^ P + 1) * D (n + P) ∧ D n < D (n + P)) :
    ∀ j n, N ≤ n → D (n + j * P) + 2 ^ (j * P) ≤ D (n + j * P + P)
  | 0, n, hn => by
    rw [Nat.zero_mul, Nat.pow_zero, Nat.add_zero]
    exact (h n hn).2
  | j + 1, n, hn => by
    have ih := growth_of_recurrence h j n hn
    have hr := (h (n + j * P) (Nat.le_trans hn (Nat.le_add_right _ _))).1
    have e1 : n + (j + 1) * P = n + j * P + P := by rw [Nat.succ_mul, Nat.add_assoc]
    have e2 : n + j * P + 2 * P = n + j * P + P + P := by omega
    have h4 : 2 ^ P * (D (n + j * P) + 2 ^ (j * P)) ≤ 2 ^ P * D (n + j * P + P) :=
      Nat.mul_le_mul_left _ ih
    rw [Nat.mul_add] at h4
    rw [e2, Nat.add_mul, Nat.one_mul] at hr
    rw [e1, Nat.succ_mul j P, Nat.pow_add, Nat.mul_comm (2 ^ (j * P)) (2 ^ P)]
    omega

/-- **The criterion by the recurrence contains the criterion by the lower bound.** The hypothesis
of `Rule30DiagramAutomaticity.not_finiteKernel_two_pow_of_d`, that for every `E` some `d (k + E)`
is less than `2^k`, implies the hypothesis of `not_finiteKernel_two_pow_of_recurrence`. -/
theorem recurrence_hyp_of_d_hyp (h : ∀ E, ∃ k, Rule30ConeCube.d (k + E) < 2 ^ k) :
    ∀ P N, 1 ≤ P → ∃ n, N ≤ n ∧
      (Rule30ConeCube.d (n + 2 * P) + 2 ^ P * Rule30ConeCube.d n ≠
          (2 ^ P + 1) * Rule30ConeCube.d (n + P) ∨
        Rule30ConeCube.d (n + P) ≤ Rule30ConeCube.d n) := by
  intro P N hP
  apply Classical.byContradiction
  intro hno
  have hall : ∀ n, N ≤ n →
      Rule30ConeCube.d (n + 2 * P) + 2 ^ P * Rule30ConeCube.d n =
        (2 ^ P + 1) * Rule30ConeCube.d (n + P) ∧
      Rule30ConeCube.d n < Rule30ConeCube.d (n + P) := fun n hn =>
    ⟨Classical.byContradiction fun h1 => hno ⟨n, hn, Or.inl h1⟩,
      Nat.lt_of_not_le fun h2 => hno ⟨n, hn, Or.inr h2⟩⟩
  obtain ⟨k, hk⟩ := h (N + 2 * P)
  have g := growth_of_recurrence hall (k / P + 1) (N + k % P) (Nat.le_add_right _ _)
  have hdm := Nat.div_add_mod k P
  have hmod := Nat.mod_lt k hP
  have e0 : (k / P + 1) * P = P * (k / P) + P := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / P) P]
  have e : N + k % P + (k / P + 1) * P + P = k + (N + 2 * P) := by
    rw [e0]
    omega
  rw [e] at g
  have hpow : 2 ^ k ≤ 2 ^ ((k / P + 1) * P) :=
    Nat.pow_le_pow_right (by decide) (by rw [e0]; omega)
  omega

end Rule30KernelDepthCeiling
end Ruliology.CellularAutomata
