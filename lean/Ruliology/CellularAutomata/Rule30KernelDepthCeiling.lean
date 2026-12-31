module

public import Ruliology.CellularAutomata.Rule30WhiteDiagonalGaps

/-!
# Rule 30: a finite kernel bounds the doubling depths and fixes their leading digits

`Rule30DiagramAutomaticity` leaves open whether the space-time diagram of the single black cell,
`diagram t j = cell t (t - j)`, is automatic in a base `2^v`. It shows that a finite `2^v`-kernel
bounds the doubling depths `d n` (`Rule30ConeCube.d`, the depth of the first black cell left of the
right edge of row `2^n`) from below, `2^k ≤ d (k + E)`, and the kit bounds them from above by the
light cone, `d n ≤ 2^(n+1)` (`Rule30ConeCube.d_bounds`). For the left diagonals
`D u t = cell t (u - t)` (`Rule30Diagonals.D`),
`Rule30KernelLineTransfer.left_evPer_of_finiteKernel` shows that a finite kernel gives `D u` an
eventual period that is linear in `u`. This module adds the time from which that period holds, and
with it a bound on `d n` from above. Write `B = 2^v`, `v ≥ 1`, and let the list `L` contain the
`B`-kernel of the diagram.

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
* `not_finiteKernel_two_pow_of_cone_liminf`, `not_isAutomatic2D_two_pow_of_cone_liminf`: if for
  every `K` some `n ≥ K` has `2^(n+1) ≤ d n + 2^(n-K)`, that is, if `(2^(n+1) - d n) / 2^n` has the
  lower limit `0`, then the diagram has no finite kernel in any base `2^v`, `v ≥ 1`, and is not
  `2^v`-automatic.

* `leading_digits_of_finiteKernel`, `leading_digits_of_isAutomatic2D`: **a finite `2^v`-kernel of
  the diagram gives `p ≥ 1`, `K` and `N` such that, for every `n ≥ N`, `2^K ≤ d n` and
  `d (n + p) / 2^(K + p) = d n / 2^K`** (division of natural numbers): from row `2^n` to row
  `2^(n + p)` the depth `d` keeps all its binary digits above the last `K` and gets `p` more.
* `bounded_shift_of_finiteKernel`: hence `d (n + p)` and `2^p d n` differ by less than
  `2^(K + p)` for every `n ≥ N`.
* `not_finiteKernel_two_pow_of_leading_digits`, `not_isAutomatic2D_two_pow_of_leading_digits`,
  `not_finiteKernel_two_pow_of_unbounded_shift`: so the diagram has no finite kernel in any base
  `2^v`, `v ≥ 1`, if for all `p ≥ 1`, `K`, `N` some `n ≥ N` has `d n < 2^K` or
  `d (n + p) / 2^(K + p) ≠ d n / 2^K`; in particular if for all `p ≥ 1`, `C`, `N` some `n ≥ N` has
  `|d (n + p) - 2^p d n| ≥ C`.
* `doubling_error_periodic_of_finiteKernel`, `doubling_error_periodic_of_isAutomatic2D`: **the
  error `d (n + p) - 2^p d n` is eventually periodic along every progression `n0 + j p`**,
  `n0 ≥ N`: there are `j1 < j2` such that it takes the same value at `n0 + (j1 + i) p` and at
  `n0 + (j2 + i) p` for every `i` (stated without subtraction). With it,
  `not_finiteKernel_two_pow_of_aperiodic_error` and
  `not_isAutomatic2D_two_pow_of_aperiodic_error`: if for all `p ≥ 1`, `N` some `n0 ≥ N` has no such
  `j1 < j2`, the diagram has no finite kernel in any base `2^v` and is not `2^v`-automatic.
* `parity_periodic_of_finiteKernel`, `not_finiteKernel_two_pow_of_aperiodic_parity`,
  `not_isAutomatic2D_two_pow_of_aperiodic_parity`: in particular the parity of `d` is eventually
  periodic along these progressions, so the diagram has no finite kernel in any base `2^v` if for
  all `p ≥ 1`, `N` some `n0 ≥ N` makes the parity of `d (n0 + j p + p)` not eventually periodic
  in `j`.
* `leading_digits_hyp_of_d_hyp`: the hypothesis of
  `Rule30DiagramAutomaticity.not_finiteKernel_two_pow_of_d` (for every `E` some `d (k + E)` is less
  than `2^k`) implies the hypothesis of `not_finiteKernel_two_pow_of_leading_digits`, so the
  criterion by the leading digits contains that criterion.

So a finite `2^v`-kernel needs `2^(n-E) ≤ d n ≤ 2^(n+1) - 2^(n-K)` for all large `n`; the lower
bound is `Rule30DiagramAutomaticity.two_pow_le_d_of_finiteKernel_two_pow`. It also needs
`d (n + p) = 2^p d n + c n` for one `p ≥ 1`, with `c` bounded and eventually periodic along the
progressions of difference `p`.

`scales_repeat` and `periodic_of_scales` are the two steps for any two-dimensional sequence `a`
and any base `b ≥ 2`: with the `b`-kernel of `a` in `L`, the sequence `t ↦ a t (2 t - u)` is
periodic with the period `b^(n + 3 |L|)` from the time `b^(n + 3 |L|)` on, as soon as `u ≤ b^n`
and the sequence has an eventual period that divides a power of `b`.

**Proof.** As `D u t = diagram t (2 t - u)`, for `u ≤ b^e` and any `r` the function
`m ↦ a t (2 t - u)`, `t = b^e m + (r mod b^e)`, `m ≥ 1`, is a kernel element at the scale `b^e`
read on one of the lines `(m, 2 m - 1 + c)`, `c ≤ 2` (`line_eq_kernel`, `kernel_on_line`). Among
the scales `n, …, n + 3 |L|` two, `i < j`, give the same element and the same `c` (`pigeon`,
`scales_repeat`). The function at the scale `j` is the function at the scale `i` read at
`b^(j-i) m + q`, so `g m = f (b^i m + (r mod b^i))` satisfies `g m = g (b^p m + q)` with
`p = j - i ≥ 1`. Iterating, `g m = g (b^(p s) m + Q_s)` with `Q_s` independent of `m`; the
arguments for two values of `m` differ by a multiple of `b^(p s)`, so for large `s` an eventual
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

For the leading digits, call a kernel element of the scale `B^e` with the time residue `0` an
element of the level `e` (`Level`). Row `B^e m` has a black cell in the block
`[B^e q, B^e (q + 1))` exactly when an element of the level `e` is black at `(m, q)`
(`block_iff_level`). The levels are subsets of `L`, so two of the levels `0, …, 2^|L|` are equal
(`subset_pigeon`), say `e1 < e2`, and then rows `B^e1 m` and `B^e2 m` have their black cells in the
same blocks, for every `m` (`scales_same_blocks`). For `m = 2^(n - v e1)` these are the rows `2^n`
and `2^(n + p)`, `p = v (e2 - e1)`. If `d n` is at least the block length `X`, then `d n / X` is
the first block `q ≥ 1` with a black cell (`block_of_d`), and the lower bound of
`Rule30DiagramAutomaticity` gives that for `n ≥ v e1 + E`.

For the periodicity, let `K = v e1`, so `B^e1 = 2^K` and `B^e2 = 2^(K + p)`, and for `n ≥ N` let
`V n` be the values of the elements of the level at `(2^(n - K), d n / 2^K)`. An element of the
level `e1` read at `(2^p m, 2^p q + t)` is an element of the level `e2` read at `(m, q)`, and the
two levels are equal. So `V n` gives the cells of row `2^n` in the block `d n / 2^K` of length
`2^K` and the cells of row `2^(n + p)` in the block `d n / 2^K` of length `2^(K + p)`
(`cells_agree`), hence the last `K` digits of `d n`, the last `K + p` digits of `d (n + p)`
(`mod_eq_of_blocks`), the error `d (n + p) - 2^p d n`, and `V (n + p)` (`split_block`,
`agree_step`). Along `n0 + j p` the values `V` are subsets of `L`, so two of them are equal, and
then all later ones repeat (`doubling_error_periodic_of_levels`).

**Scope.** This does not prove that the diagram is not `2^v`-automatic, and it proves neither the
linear time nor `d n + 2^(n-K) < 2^(n+1)` without the finite kernel. The hypothesis of
`not_finiteKernel_two_pow_of_cone_liminf` is open and is not expected to hold (the computed values
of `d n` are far below `2^(n+1)`), so this criterion is not expected to apply; it bounds the open
base-two case from the side opposite to `Rule30DiagramAutomaticity.not_finiteKernel_two_pow_of_d`.
That a finite kernel makes the eventual periods of the left diagonals linear is
`Rule30KernelLineTransfer.left_evPer_of_finiteKernel`; what is added here is the time from which
the period holds. The hypotheses of the criteria by the leading digits, by the doubling error and
by the parity are open as well; nothing here proves them. The closed form of `d n` on residue
classes of `n` that follows from the periodic error is not derived, and the period `j2 - j1` may
depend on `n0`. Nothing is claimed about the center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30KernelDepthCeiling

set_option autoImplicit false

open Rule30Diagonals Rule30RightPeriods Rule30LeftUnbounded Rule30DiagramAutomaticity
open Rule30KernelLineTransfer (D_eq_diagram)

/-! ### A kernel on the lines `j = 2 t - u` -/

/-- The pigeonhole principle: `k + 1` values below `k` are not all different
(`Rule30LeftUnbounded.pigeonhole`). -/
theorem pigeon (k : Nat) (f : Nat → Nat) (h : ∀ i, i ≤ k → f i < k) :
    ∃ i j, i < j ∧ j ≤ k ∧ f i = f j :=
  Classical.byContradiction fun hno => by
    have hinj : ∀ i j, i < k + 1 → j < k + 1 → f i = f j → i = j := by
      intro i j hi hj he
      rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact absurd ⟨i, j, hlt, Nat.le_of_lt_succ hj, he⟩ hno
      · exact heq
      · exact absurd ⟨j, i, hgt, Nat.le_of_lt_succ hi, he.symm⟩ hno
    exact absurd (Rule30LeftUnbounded.pigeonhole k (k + 1) f
      (fun i hi => h i (Nat.le_of_lt_succ hi)) hinj) (Nat.not_succ_le_self k)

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
  obtain ⟨i, j, hij, hjk, he⟩ := pigeon (3 * L.length)
    (fun i => 3 * (Classical.choose (H i)).1.val + (Classical.choose (H i)).2)
    (fun i _ => by
      have h1 := (Classical.choose (H i)).1.isLt
      have h2 := (Classical.choose_spec (H i)).1
      have h3 : 3 * (Classical.choose (H i)).1.val + (Classical.choose (H i)).2 <
          3 * L.length := by omega
      exact h3)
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

/-- **A criterion in base `2^v`.** If for every `K` some `n ≥ K` has
`2^(n+1) ≤ d n + 2^(n-K)`, so that `(2^(n+1) - d n) / 2^n` has the lower limit `0`, then the
diagram has no finite kernel in any base `2^v`, `v ≥ 1`. The hypothesis is open. -/
theorem not_finiteKernel_two_pow_of_cone_liminf
    (h : ∀ K, ∃ n, K ≤ n ∧ 2 ^ (n + 1) ≤ Rule30ConeCube.d n + 2 ^ (n - K))
    {v : Nat} (hv : 1 ≤ v) : ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨K, hc⟩ := ceiling_of_finiteKernel hv hK
  obtain ⟨n, hn, hge⟩ := h K
  have := hc n hn
  omega

/-- Under the same open hypothesis the diagram is not `2^v`-automatic. -/
theorem not_isAutomatic2D_two_pow_of_cone_liminf
    (h : ∀ K, ∃ n, K ≤ n ∧ 2 ^ (n + 1) ≤ Rule30ConeCube.d n + 2 ^ (n - K))
    {v : Nat} (hv : 1 ≤ v) : ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_cone_liminf h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

/-! ### The leading binary digits of the doubling depths -/

/-- The pigeonhole principle for subsets of `{0, …, k - 1}`: among `2^k + 1` of them two are
equal (`Rule30Jen.pigeonhole`). -/
theorem subset_pigeon (k : Nat) (P : Nat → Nat → Bool) :
    ∃ e1 e2, e1 < e2 ∧ e2 ≤ 2 ^ k ∧ ∀ i, i < k → P e1 i = P e2 i := by
  obtain ⟨e1, e2, h12, h2, he⟩ :=
    Rule30Jen.pigeonhole k (fun e => (List.range k).map (P e)) (fun e => by simp)
  exact ⟨e1, e2, h12, h2, fun i hi => List.map_inj_left.1 he i (List.mem_range.2 hi)⟩

/-- `g` is an element of the `b`-kernel of `a` at the scale `b^e` with the time residue `0`. -/
def Level (b : Nat) (a : Nat → Nat → Bool) (e : Nat) (g : Nat → Nat → Bool) : Prop :=
  ∃ s, s < b ^ e ∧ ∀ m q, a (b ^ e * m) (b ^ e * q + s) = g m q

/-- Row `b^e m` of `a` has a black cell in the block `[b^e q, b^e (q + 1))` exactly when some
kernel element of the scale `b^e` with the time residue `0` is black at `(m, q)`. -/
theorem block_iff_level {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) (e m q : Nat) :
    (∃ s, s < b ^ e ∧ a (b ^ e * m) (b ^ e * q + s) = true) ↔
      ∃ g, g ∈ L ∧ Level b a e g ∧ g m q = true := by
  constructor
  · rintro ⟨s, hs, hbl⟩
    obtain ⟨g, hgL, hg⟩ := hL e 0 s (Nat.pow_pos hb) hs
    have hg' : ∀ m q, a (b ^ e * m) (b ^ e * q + s) = g m q := fun m q => hg m q
    exact ⟨g, hgL, ⟨s, hs, hg'⟩, by rw [← hg' m q]; exact hbl⟩
  · rintro ⟨g, _, ⟨s, hs, hg⟩, hgm⟩
    exact ⟨s, hs, by rw [hg m q]; exact hgm⟩

/-- **Two scales with the same level.** Among the scales `0, …, 2^|L|` two, `e1 < e2`, have the
same kernel elements with the time residue `0` in the list `L`. -/
theorem levels_equal (b : Nat) (a : Nat → Nat → Bool) (L : List (Nat → Nat → Bool)) :
    ∃ e1 e2, e1 < e2 ∧ e2 ≤ 2 ^ L.length ∧
      ∀ g, g ∈ L → (Level b a e1 g ↔ Level b a e2 g) := by
  classical
  obtain ⟨e1, e2, h12, h2, he⟩ := subset_pigeon L.length
    (fun e i => decide (∃ g, L[i]? = some g ∧ Level b a e g))
  have hto : ∀ x y, (∀ i, i < L.length →
      decide (∃ g, L[i]? = some g ∧ Level b a x g) =
        decide (∃ g, L[i]? = some g ∧ Level b a y g)) →
      ∀ g, g ∈ L → Level b a x g → Level b a y g := by
    intro x y hxy g hgL hlev
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hgL
    obtain ⟨hil, _⟩ := List.getElem?_eq_some_iff.1 hi
    have h1 : decide (∃ g, L[i]? = some g ∧ Level b a x g) = true :=
      decide_eq_true ⟨g, hi, hlev⟩
    rw [hxy i hil] at h1
    obtain ⟨g', hg', hlev'⟩ := of_decide_eq_true h1
    rw [hi] at hg'
    cases Option.some.inj hg'
    exact hlev'
  exact ⟨e1, e2, h12, h2, fun g hg =>
    ⟨hto e1 e2 he g hg, hto e2 e1 (fun i hi => (he i hi).symm) g hg⟩⟩

/-- Two scales with the same level have the same blocks: for all `m` and `q`, row `b^e1 m` has a
black cell in the block `q` of length `b^e1` exactly when row `b^e2 m` has one in the block `q` of
length `b^e2`. -/
theorem same_blocks_of_levels {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) {e1 e2 : Nat}
    (hlev : ∀ g, g ∈ L → (Level b a e1 g ↔ Level b a e2 g)) (m q : Nat) :
    (∃ s, s < b ^ e1 ∧ a (b ^ e1 * m) (b ^ e1 * q + s) = true) ↔
      ∃ s, s < b ^ e2 ∧ a (b ^ e2 * m) (b ^ e2 * q + s) = true := by
  rw [block_iff_level hb hL, block_iff_level hb hL]
  constructor
  · rintro ⟨g, hgL, hl, hgm⟩
    exact ⟨g, hgL, (hlev g hgL).1 hl, hgm⟩
  · rintro ⟨g, hgL, hl, hgm⟩
    exact ⟨g, hgL, (hlev g hgL).2 hl, hgm⟩

/-- **Two scales with the same blocks.** If the list `L` contains the `b`-kernel of `a`, there are
two scales `e1 < e2 ≤ 2^|L|` such that, for all `m` and `q`, row `b^e1 m` has a black cell in the
block `q` of length `b^e1` exactly when row `b^e2 m` has one in the block `q` of length `b^e2`. -/
theorem scales_same_blocks {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n) :
    ∃ e1 e2, e1 < e2 ∧ e2 ≤ 2 ^ L.length ∧ ∀ m q,
      ((∃ s, s < b ^ e1 ∧ a (b ^ e1 * m) (b ^ e1 * q + s) = true) ↔
        ∃ s, s < b ^ e2 ∧ a (b ^ e2 * m) (b ^ e2 * q + s) = true) := by
  obtain ⟨e1, e2, h12, h2, hlev⟩ := levels_equal b a L
  exact ⟨e1, e2, h12, h2, same_blocks_of_levels hb hL hlev⟩

/-- If row `2^n` is row `X m` and `X ≤ d n`, then `d n / X` is the first block `q ≥ 1` of length
`X` in which that row has a black cell. -/
theorem block_of_d {n X m : Nat} (hX : 0 < X) (hrow : 2 ^ n = X * m)
    (hd : X ≤ Rule30ConeCube.d n) :
    1 ≤ Rule30ConeCube.d n / X ∧
      (∃ s, s < X ∧ diagram (X * m) (X * (Rule30ConeCube.d n / X) + s) = true) ∧
      ∀ q, 1 ≤ q → q < Rule30ConeCube.d n / X →
        ¬ ∃ s, s < X ∧ diagram (X * m) (X * q + s) = true := by
  obtain ⟨_, hb, hw⟩ := Rule30ConeCube.d_spec n
  refine ⟨Nat.div_pos hd hX, ⟨Rule30ConeCube.d n % X, Nat.mod_lt _ hX, ?_⟩, ?_⟩
  · rw [Nat.div_add_mod, ← hrow]
    rw [Rule30ConeCube.f_eq_R] at hb
    exact hb
  · rintro q hq1 hq ⟨s, hs, hbl⟩
    have h2 : X * (q + 1) ≤ X * (Rule30ConeCube.d n / X) := Nat.mul_le_mul_left _ hq
    have h4 : X * (Rule30ConeCube.d n / X) ≤ Rule30ConeCube.d n := Nat.mul_div_le _ _
    rw [Nat.mul_add, Nat.mul_one] at h2
    have h5 : X * 1 ≤ X * q := Nat.mul_le_mul_left _ hq1
    rw [Nat.mul_one] at h5
    have hwh := hw (X * q + s) (by omega) (by omega)
    rw [← hrow] at hbl
    rw [Rule30ConeCube.f_eq_R] at hwh
    have hbl' : R (X * q + s) (2 ^ n) = true := hbl
    rw [hwh] at hbl'
    exact absurd hbl' (by decide)

/-- Two predicates that agree have the same first positive witness. -/
theorem first_unique {P Q : Nat → Prop} (h : ∀ q, P q ↔ Q q) {x y : Nat}
    (hx1 : 1 ≤ x) (hx : P x) (hxm : ∀ q, 1 ≤ q → q < x → ¬ P q)
    (hy1 : 1 ≤ y) (hy : Q y) (hym : ∀ q, 1 ≤ q → q < y → ¬ Q q) : x = y := by
  rcases Nat.lt_trichotomy x y with hlt | heq | hgt
  · exact absurd ((h x).1 hx) (hym x hx1 hlt)
  · exact heq
  · exact absurd ((h y).2 hy) (hxm y hy1 hgt)

/-- The leading digits from two scales with the same blocks: with `K = v e1`, `p = v (e2 - e1)`
and the lower bound `2^k ≤ d (k + E)`, every `n ≥ K + E` has `2^K ≤ d n`, `2^(K + p) ≤ d (n + p)`
and `d (n + p) / 2^(K + p) = d n / 2^K`. -/
theorem leading_digits_of_blocks {v E e1 e2 : Nat}
    (hE : ∀ k, 2 ^ k ≤ Rule30ConeCube.d (k + E)) (h12 : e1 < e2)
    (hrep : ∀ m q, ((∃ s, s < (2 ^ v) ^ e1 ∧
        diagram ((2 ^ v) ^ e1 * m) ((2 ^ v) ^ e1 * q + s) = true) ↔
      ∃ s, s < (2 ^ v) ^ e2 ∧ diagram ((2 ^ v) ^ e2 * m) ((2 ^ v) ^ e2 * q + s) = true))
    {n : Nat} (hn : v * e1 + E ≤ n) :
    2 ^ (v * e1) ≤ Rule30ConeCube.d n ∧
      2 ^ (v * e1 + v * (e2 - e1)) ≤ Rule30ConeCube.d (n + v * (e2 - e1)) ∧
      Rule30ConeCube.d (n + v * (e2 - e1)) / 2 ^ (v * e1 + v * (e2 - e1)) =
        Rule30ConeCube.d n / 2 ^ (v * e1) := by
  have hA : (2 ^ v) ^ e1 = 2 ^ (v * e1) := (Nat.pow_mul 2 v e1).symm
  have t0 : e1 + (e2 - e1) = e2 := by omega
  have hB : (2 ^ v) ^ e2 = 2 ^ (v * e1 + v * (e2 - e1)) := by
    rw [← Nat.mul_add, t0]
    exact (Nat.pow_mul 2 v e2).symm
  rw [hA, hB] at hrep
  have t1 : v * e1 + (n - v * e1) = n := by omega
  have t2 : v * e1 + v * (e2 - e1) + (n - v * e1) = n + v * (e2 - e1) := by omega
  have hrow1 : 2 ^ n = 2 ^ (v * e1) * 2 ^ (n - v * e1) := by rw [← Nat.pow_add, t1]
  have hrow2 : 2 ^ (n + v * (e2 - e1)) = 2 ^ (v * e1 + v * (e2 - e1)) * 2 ^ (n - v * e1) := by
    rw [← Nat.pow_add, t2]
  have hd1 : 2 ^ (v * e1) ≤ Rule30ConeCube.d n := by
    have h1 := hE (n - E)
    have t3 : n - E + E = n := by omega
    rw [t3] at h1
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
  have hd2 : 2 ^ (v * e1 + v * (e2 - e1)) ≤ Rule30ConeCube.d (n + v * (e2 - e1)) := by
    have h1 := hE (n + v * (e2 - e1) - E)
    have t3 : n + v * (e2 - e1) - E + E = n + v * (e2 - e1) := by omega
    rw [t3] at h1
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
  obtain ⟨a1, a2, a3⟩ := block_of_d (Nat.two_pow_pos _) hrow1 hd1
  obtain ⟨b1, b2, b3⟩ := block_of_d (Nat.two_pow_pos _) hrow2 hd2
  exact ⟨hd1, hd2,
    first_unique (fun q => (hrep (2 ^ (n - v * e1)) q).symm) b1 b2 b3 a1 a2 a3⟩

/-- **A finite kernel fixes the leading binary digits of the doubling depths.** If the diagram has
a finite `2^v`-kernel, `v ≥ 1`, there are `p ≥ 1`, `K` and `N` such that for every `n ≥ N`:
`2^K ≤ d n`, and `d (n + p)` without its last `K + p` binary digits is `d n` without its last `K`
binary digits. -/
theorem leading_digits_of_finiteKernel {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) :
    ∃ p K N, 1 ≤ p ∧ ∀ n, N ≤ n → 2 ^ K ≤ Rule30ConeCube.d n ∧
      Rule30ConeCube.d (n + p) / 2 ^ (K + p) = Rule30ConeCube.d n / 2 ^ K := by
  obtain ⟨E, hE⟩ := two_pow_le_d_of_finiteKernel_two_pow hv h
  obtain ⟨L, hL⟩ := h
  obtain ⟨e1, e2, h12, _, hrep⟩ := scales_same_blocks (Nat.two_pow_pos v) hL
  refine ⟨v * (e2 - e1), v * e1, v * e1 + E, Nat.mul_pos (by omega) (by omega), fun n hn => ?_⟩
  obtain ⟨a, _, c⟩ := leading_digits_of_blocks hE h12 hrep hn
  exact ⟨a, c⟩

/-- The same for an automaton in a base `2^v`. -/
theorem leading_digits_of_isAutomatic2D {v : Nat} (hv : 1 ≤ v)
    (h : IsAutomatic2D (2 ^ v) diagram) :
    ∃ p K N, 1 ≤ p ∧ ∀ n, N ≤ n → 2 ^ K ≤ Rule30ConeCube.d n ∧
      Rule30ConeCube.d (n + p) / 2 ^ (K + p) = Rule30ConeCube.d n / 2 ^ K :=
  leading_digits_of_finiteKernel hv (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) h)

/-- If `b / (X Y) = a / X` (division of natural numbers), then `b` and `Y a` differ by less than
`X Y`. -/
theorem shift_bound {a b X Y : Nat} (hX : 0 < X) (hY : 0 < Y) (h : b / (X * Y) = a / X) :
    b < Y * a + X * Y ∧ Y * a < b + X * Y := by
  obtain ⟨r2, hb, hb'⟩ : ∃ r2, X * Y * (a / X) + r2 = b ∧ r2 < X * Y :=
    ⟨b % (X * Y), by rw [← h]; exact Nat.div_add_mod b (X * Y),
      Nat.mod_lt _ (Nat.mul_pos hX hY)⟩
  obtain ⟨r1, ha, ha'⟩ : ∃ r1, X * (a / X) + r1 = a ∧ r1 < X :=
    ⟨a % X, Nat.div_add_mod a X, Nat.mod_lt a hX⟩
  generalize a / X = Q at ha hb
  subst ha
  subst hb
  have e : Y * (X * Q + r1) = X * Y * Q + Y * r1 := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm Y X]
  have hl : Y * r1 + Y ≤ X * Y := by
    have h3 : Y * (r1 + 1) ≤ Y * X := Nat.mul_le_mul_left Y ha'
    rwa [Nat.mul_add, Nat.mul_one, Nat.mul_comm Y X] at h3
  rw [e]
  constructor <;> omega

/-- **A finite kernel makes the doubling depths double up to a bounded error.** If the diagram has
a finite `2^v`-kernel, `v ≥ 1`, there are `p ≥ 1`, `C` and `N` such that
`|d (n + p) - 2^p d n| < C` for every `n ≥ N`. -/
theorem bounded_shift_of_finiteKernel {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) :
    ∃ p C N, 1 ≤ p ∧ ∀ n, N ≤ n →
      Rule30ConeCube.d (n + p) < 2 ^ p * Rule30ConeCube.d n + C ∧
        2 ^ p * Rule30ConeCube.d n < Rule30ConeCube.d (n + p) + C := by
  obtain ⟨p, K, N, hp, hall⟩ := leading_digits_of_finiteKernel hv h
  refine ⟨p, 2 ^ K * 2 ^ p, N, hp, fun n hn => ?_⟩
  have hq := (hall n hn).2
  rw [Nat.pow_add] at hq
  exact shift_bound (Nat.two_pow_pos K) (Nat.two_pow_pos p) hq

/-- **A criterion by the leading digits.** If for all `p ≥ 1`, `K` and `N` some `n ≥ N` has
`d n < 2^K` or `⌊d (n + p) / 2^(K + p)⌋ ≠ ⌊d n / 2^K⌋`, then the diagram has no finite kernel in
any base `2^v`, `v ≥ 1`. -/
theorem not_finiteKernel_two_pow_of_leading_digits
    (h : ∀ p K N, 1 ≤ p → ∃ n, N ≤ n ∧ (Rule30ConeCube.d n < 2 ^ K ∨
      Rule30ConeCube.d (n + p) / 2 ^ (K + p) ≠ Rule30ConeCube.d n / 2 ^ K))
    {v : Nat} (hv : 1 ≤ v) : ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨p, K, N, hp, hall⟩ := leading_digits_of_finiteKernel hv hK
  obtain ⟨n, hn, hor⟩ := h p K N hp
  obtain ⟨h1, h2⟩ := hall n hn
  rcases hor with h3 | h3
  · exact absurd h1 (Nat.not_le.2 h3)
  · exact h3 h2

/-- The same for an automaton in a base `2^v`. -/
theorem not_isAutomatic2D_two_pow_of_leading_digits
    (h : ∀ p K N, 1 ≤ p → ∃ n, N ≤ n ∧ (Rule30ConeCube.d n < 2 ^ K ∨
      Rule30ConeCube.d (n + p) / 2 ^ (K + p) ≠ Rule30ConeCube.d n / 2 ^ K))
    {v : Nat} (hv : 1 ≤ v) : ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_leading_digits h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

/-- **A criterion by the doubling error.** If for all `p ≥ 1`, `C` and `N` some `n ≥ N` has
`|d (n + p) - 2^p d n| ≥ C`, then the diagram has no finite kernel in any base `2^v`, `v ≥ 1`. -/
theorem not_finiteKernel_two_pow_of_unbounded_shift
    (h : ∀ p C N, 1 ≤ p → ∃ n, N ≤ n ∧
      (2 ^ p * Rule30ConeCube.d n + C ≤ Rule30ConeCube.d (n + p) ∨
        Rule30ConeCube.d (n + p) + C ≤ 2 ^ p * Rule30ConeCube.d n))
    {v : Nat} (hv : 1 ≤ v) : ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨p, C, N, hp, hall⟩ := bounded_shift_of_finiteKernel hv hK
  obtain ⟨n, hn, hor⟩ := h p C N hp
  obtain ⟨h1, h2⟩ := hall n hn
  rcases hor with h3 | h3
  · exact absurd h1 (Nat.not_lt.2 h3)
  · exact absurd h2 (Nat.not_lt.2 h3)

/-- **The criterion by the leading digits contains the criterion of
`Rule30DiagramAutomaticity.not_finiteKernel_two_pow_of_d`**: if for every `E` some `d (k + E)` is
less than `2^k`, then the hypothesis of `not_finiteKernel_two_pow_of_leading_digits` holds. -/
theorem leading_digits_hyp_of_d_hyp (h : ∀ E, ∃ k, Rule30ConeCube.d (k + E) < 2 ^ k) :
    ∀ p K N, 1 ≤ p → ∃ n, N ≤ n ∧ (Rule30ConeCube.d n < 2 ^ K ∨
      Rule30ConeCube.d (n + p) / 2 ^ (K + p) ≠ Rule30ConeCube.d n / 2 ^ K) := by
  intro p K N hp
  refine Classical.byContradiction fun hcon => ?_
  have hall : ∀ n, N ≤ n → 2 ^ K ≤ Rule30ConeCube.d n ∧
      Rule30ConeCube.d (n + p) / 2 ^ (K + p) = Rule30ConeCube.d n / 2 ^ K := fun n hn =>
    ⟨Nat.not_lt.1 fun hlt => hcon ⟨n, hn, Or.inl hlt⟩,
      Classical.byContradiction fun hne => hcon ⟨n, hn, Or.inr hne⟩⟩
  have grow : ∀ n0, N ≤ n0 → ∀ j, 2 ^ (K + j * p) ≤ Rule30ConeCube.d (n0 + j * p) := by
    intro n0 hn0 j
    induction j with
    | zero =>
      rw [Nat.zero_mul]
      exact (hall n0 hn0).1
    | succ j ih =>
      have hq := (hall (n0 + j * p) (by omega)).2
      have h1 : 2 ^ (j * p) ≤ Rule30ConeCube.d (n0 + j * p) / 2 ^ K := by
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos K), ← Nat.pow_add, Nat.add_comm (j * p) K]
        exact ih
      rw [← hq] at h1
      have h2 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (K + p))).1 h1
      rw [← Nat.pow_add] at h2
      have e1 : j * p + (K + p) = K + (j + 1) * p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have e2 : n0 + j * p + p = n0 + (j + 1) * p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [e1, e2] at h2
      exact h2
  obtain ⟨k, hk⟩ := h (N + p)
  obtain ⟨Qd, r, hdm, hr⟩ : ∃ Qd r, p * Qd + r = k + p ∧ r < p :=
    ⟨(k + p) / p, (k + p) % p, Nat.div_add_mod _ _, Nat.mod_lt _ hp⟩
  have hg := grow (N + r) (Nat.le_add_right N r) Qd
  have e3 : N + r + Qd * p = k + (N + p) := by
    rw [Nat.mul_comm Qd p]; omega
  rw [e3] at hg
  have hle : 2 ^ k ≤ 2 ^ (K + Qd * p) :=
    Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm Qd p]; omega)
  exact absurd (Nat.lt_of_lt_of_le hk (Nat.le_trans hle hg)) (Nat.lt_irrefl _)

/-! ### The doubling error is eventually periodic -/

/-- If the kernel elements of the level `e` take the same values at `(m, q)` and at `(m', q')`,
then rows `b^e m` and `b^e m'` agree on the blocks `q` and `q'` of length `b^e`. -/
theorem cells_agree {b : Nat} (hb : 0 < b) {a : Nat → Nat → Bool}
    {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, a (b ^ e * m + r) (b ^ e * n + s) = g m n)
    {e m q m' q' : Nat}
    (hag : ∀ g, g ∈ L → Level b a e g → g m q = g m' q') (s : Nat) (hs : s < b ^ e) :
    a (b ^ e * m) (b ^ e * q + s) = a (b ^ e * m') (b ^ e * q' + s) := by
  obtain ⟨g, hgL, hg⟩ := hL e 0 s (Nat.pow_pos hb) hs
  have hg' : ∀ m q, a (b ^ e * m) (b ^ e * q + s) = g m q := fun m q => hg m q
  rw [hg', hg']
  exact hag g hgL ⟨s, hs, hg'⟩

/-- One half of `mod_eq_of_blocks`. -/
theorem mod_le_of_blocks {n n' X m m' : Nat} (hX : 0 < X) (hrow : 2 ^ n = X * m)
    (hrow' : 2 ^ n' = X * m') (hd' : X ≤ Rule30ConeCube.d n')
    (hag : ∀ s, s < X → diagram (X * m) (X * (Rule30ConeCube.d n / X) + s) =
      diagram (X * m') (X * (Rule30ConeCube.d n' / X) + s)) :
    Rule30ConeCube.d n' % X ≤ Rule30ConeCube.d n % X := by
  obtain ⟨_, hb, _⟩ := Rule30ConeCube.d_spec n
  rw [Rule30ConeCube.f_eq_R] at hb
  have hb1 : diagram (X * m) (X * (Rule30ConeCube.d n / X) + Rule30ConeCube.d n % X) = true := by
    rw [Nat.div_add_mod, ← hrow]
    exact hb
  rw [hag _ (Nat.mod_lt _ hX), ← hrow'] at hb1
  have h5 : X * 1 ≤ X * (Rule30ConeCube.d n' / X) := Nat.mul_le_mul_left X (Nat.div_pos hd' hX)
  rw [Nat.mul_one] at h5
  have hle := d_le_of_black_row (Nat.le_trans (Nat.le_trans hX h5) (Nat.le_add_right _ _)) hb1
  have h6 := Nat.div_add_mod (Rule30ConeCube.d n') X
  omega

/-- If rows `2^n = X m` and `2^n' = X m'` agree on their first blocks `q ≥ 1` with a black cell,
then `d n` and `d n'` have the same remainder modulo the block length `X`. -/
theorem mod_eq_of_blocks {n n' X m m' : Nat} (hX : 0 < X) (hrow : 2 ^ n = X * m)
    (hrow' : 2 ^ n' = X * m') (hd : X ≤ Rule30ConeCube.d n) (hd' : X ≤ Rule30ConeCube.d n')
    (hag : ∀ s, s < X → diagram (X * m) (X * (Rule30ConeCube.d n / X) + s) =
      diagram (X * m') (X * (Rule30ConeCube.d n' / X) + s)) :
    Rule30ConeCube.d n % X = Rule30ConeCube.d n' % X :=
  Nat.le_antisymm (mod_le_of_blocks hX hrow' hrow hd (fun s hs => (hag s hs).symm))
    (mod_le_of_blocks hX hrow hrow' hd' hag)

/-- A cell of the block `D / X` of length `X` lies in the block `D / (X Y)` of length `X Y`. -/
theorem split_block {D X Y s : Nat} (hX : 0 < X) (hY : 0 < Y) (hs : s < X) :
    X * (D / X) + s = X * Y * (D / (X * Y)) + (X * (D % (X * Y) / X) + s) ∧
      X * (D % (X * Y) / X) + s < X * Y := by
  have h1 := Nat.div_add_mod D (X * Y)
  have h2 : D / X = Y * (D / (X * Y)) + D % (X * Y) / X := by
    calc D / X = (X * (Y * (D / (X * Y))) + D % (X * Y)) / X := by
          rw [← Nat.mul_assoc, h1]
      _ = Y * (D / (X * Y)) + D % (X * Y) / X := Nat.mul_add_div hX _ _
  have ht : D % (X * Y) / X < Y := Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hX hY))
  have h3 : X * (D % (X * Y) / X + 1) ≤ X * Y := Nat.mul_le_mul_left X ht
  rw [Nat.mul_add, Nat.mul_one] at h3
  refine ⟨?_, by omega⟩
  rw [h2, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- **One step.** Let the levels `e1 < e2` be equal, `B^e1 = 2^K`, `B^e2 = 2^(K + p)`, and let rows
`2^n` and `2^n'` have their leading digits fixed as in `leading_digits_of_blocks`. If every element
of the level takes the same value at `(2^(n - K), d n / 2^K)` and at `(2^(n' - K), d n' / 2^K)`,
then `d (n + p) - 2^p d n = d (n' + p) - 2^p d n'`, and the same agreement holds for `n + p` and
`n' + p`. -/
theorem agree_step {v : Nat} {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < (2 ^ v) ^ e → s < (2 ^ v) ^ e →
      ∃ g ∈ L, ∀ m n, diagram ((2 ^ v) ^ e * m + r) ((2 ^ v) ^ e * n + s) = g m n)
    {e1 e2 K p : Nat} (hK : (2 ^ v) ^ e1 = 2 ^ K) (hKp : (2 ^ v) ^ e2 = 2 ^ K * 2 ^ p)
    (hlev : ∀ g, g ∈ L → Level (2 ^ v) diagram e2 g → Level (2 ^ v) diagram e1 g)
    {n n' : Nat} (hn : K ≤ n) (hn' : K ≤ n')
    (hd1 : 2 ^ K ≤ Rule30ConeCube.d n) (hd1' : 2 ^ K ≤ Rule30ConeCube.d n')
    (hd2 : 2 ^ K * 2 ^ p ≤ Rule30ConeCube.d (n + p))
    (hd2' : 2 ^ K * 2 ^ p ≤ Rule30ConeCube.d (n' + p))
    (hq : Rule30ConeCube.d (n + p) / (2 ^ K * 2 ^ p) = Rule30ConeCube.d n / 2 ^ K)
    (hq' : Rule30ConeCube.d (n' + p) / (2 ^ K * 2 ^ p) = Rule30ConeCube.d n' / 2 ^ K)
    (hag : ∀ g, g ∈ L → Level (2 ^ v) diagram e1 g →
      g (2 ^ (n - K)) (Rule30ConeCube.d n / 2 ^ K) =
        g (2 ^ (n' - K)) (Rule30ConeCube.d n' / 2 ^ K)) :
    (Rule30ConeCube.d (n + p) + 2 ^ p * Rule30ConeCube.d n' =
        Rule30ConeCube.d (n' + p) + 2 ^ p * Rule30ConeCube.d n) ∧
      ∀ g, g ∈ L → Level (2 ^ v) diagram e1 g →
        g (2 ^ (n + p - K)) (Rule30ConeCube.d (n + p) / 2 ^ K) =
          g (2 ^ (n' + p - K)) (Rule30ConeCube.d (n' + p) / 2 ^ K) := by
  have hB : 0 < 2 ^ v := Nat.two_pow_pos v
  have hX : 0 < 2 ^ K := Nat.two_pow_pos K
  have hY : 0 < 2 ^ p := Nat.two_pow_pos p
  have hXY : 0 < 2 ^ K * 2 ^ p := Nat.mul_pos hX hY
  have t1 : K + (n - K) = n := by omega
  have t1' : K + (n' - K) = n' := by omega
  have hrow1 : 2 ^ n = 2 ^ K * 2 ^ (n - K) := by rw [← Nat.pow_add, t1]
  have hrow1' : 2 ^ n' = 2 ^ K * 2 ^ (n' - K) := by rw [← Nat.pow_add, t1']
  have t2 : K + p + (n - K) = n + p := by omega
  have t2' : K + p + (n' - K) = n' + p := by omega
  have hrow2 : 2 ^ (n + p) = 2 ^ K * 2 ^ p * 2 ^ (n - K) := by
    rw [← Nat.pow_add, ← Nat.pow_add, t2]
  have hrow2' : 2 ^ (n' + p) = 2 ^ K * 2 ^ p * 2 ^ (n' - K) := by
    rw [← Nat.pow_add, ← Nat.pow_add, t2']
  have c1 : ∀ s, s < 2 ^ K →
      diagram (2 ^ K * 2 ^ (n - K)) (2 ^ K * (Rule30ConeCube.d n / 2 ^ K) + s) =
        diagram (2 ^ K * 2 ^ (n' - K)) (2 ^ K * (Rule30ConeCube.d n' / 2 ^ K) + s) := by
    have h := cells_agree hB hL (e := e1) (m := 2 ^ (n - K)) (q := Rule30ConeCube.d n / 2 ^ K)
      (m' := 2 ^ (n' - K)) (q' := Rule30ConeCube.d n' / 2 ^ K) hag
    rwa [hK] at h
  have c2 : ∀ s, s < 2 ^ K * 2 ^ p →
      diagram (2 ^ K * 2 ^ p * 2 ^ (n - K))
          (2 ^ K * 2 ^ p * (Rule30ConeCube.d n / 2 ^ K) + s) =
        diagram (2 ^ K * 2 ^ p * 2 ^ (n' - K))
          (2 ^ K * 2 ^ p * (Rule30ConeCube.d n' / 2 ^ K) + s) := by
    have h := cells_agree hB hL (e := e2) (m := 2 ^ (n - K)) (q := Rule30ConeCube.d n / 2 ^ K)
      (m' := 2 ^ (n' - K)) (q' := Rule30ConeCube.d n' / 2 ^ K)
      (fun g hg hl => hag g hg (hlev g hg hl))
    rwa [hKp] at h
  have m1 : Rule30ConeCube.d n % 2 ^ K = Rule30ConeCube.d n' % 2 ^ K :=
    mod_eq_of_blocks hX hrow1 hrow1' hd1 hd1' c1
  have m2 : Rule30ConeCube.d (n + p) % (2 ^ K * 2 ^ p) =
      Rule30ConeCube.d (n' + p) % (2 ^ K * 2 ^ p) :=
    mod_eq_of_blocks hXY hrow2 hrow2' hd2 hd2' (by rw [hq, hq']; exact c2)
  refine ⟨?_, fun g _ hl => ?_⟩
  · have a1 := Nat.div_add_mod (Rule30ConeCube.d n) (2 ^ K)
    have a1' := Nat.div_add_mod (Rule30ConeCube.d n') (2 ^ K)
    have a2 := Nat.div_add_mod (Rule30ConeCube.d (n + p)) (2 ^ K * 2 ^ p)
    have a2' := Nat.div_add_mod (Rule30ConeCube.d (n' + p)) (2 ^ K * 2 ^ p)
    rw [hq] at a2
    rw [hq'] at a2'
    rw [m1] at a1
    rw [m2] at a2
    have tz : ∀ z, 2 ^ K * 2 ^ p * z = 2 ^ p * (2 ^ K * z) := fun z => by
      rw [Nat.mul_comm (2 ^ K) (2 ^ p), Nat.mul_assoc]
    have b1 : 2 ^ p * Rule30ConeCube.d n =
        2 ^ p * (2 ^ K * (Rule30ConeCube.d n / 2 ^ K)) +
          2 ^ p * (Rule30ConeCube.d n' % 2 ^ K) := by
      rw [← Nat.mul_add, a1]
    have b1' : 2 ^ p * Rule30ConeCube.d n' =
        2 ^ p * (2 ^ K * (Rule30ConeCube.d n' / 2 ^ K)) +
          2 ^ p * (Rule30ConeCube.d n' % 2 ^ K) := by
      rw [← Nat.mul_add, a1']
    rw [tz] at a2 a2'
    omega
  · obtain ⟨s, hs, hg⟩ := hl
    rw [hK] at hs hg
    have r1 : 2 ^ K * 2 ^ (n + p - K) = 2 ^ K * 2 ^ p * 2 ^ (n - K) := by
      have t : K + (n + p - K) = K + p + (n - K) := by omega
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, t]
    have r1' : 2 ^ K * 2 ^ (n' + p - K) = 2 ^ K * 2 ^ p * 2 ^ (n' - K) := by
      have t : K + (n' + p - K) = K + p + (n' - K) := by omega
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, t]
    obtain ⟨sp1, _⟩ := split_block (D := Rule30ConeCube.d (n + p)) hX hY hs
    obtain ⟨sp1', sp2'⟩ := split_block (D := Rule30ConeCube.d (n' + p)) hX hY hs
    rw [← hg, ← hg, r1, r1', sp1, sp1', hq, hq', m2]
    exact c2 _ sp2'

/-- The periodicity of the doubling error from two equal levels: the values of the elements of the
level at `(2^(n - K), d n / 2^K)`, `n = n0 + j p`, repeat for two `j1 < j2` (`subset_pigeon`), and
`agree_step` carries the repetition to all later `j`. -/
theorem doubling_error_periodic_of_levels {v : Nat} {L : List (Nat → Nat → Bool)}
    (hL : ∀ e r s, r < (2 ^ v) ^ e → s < (2 ^ v) ^ e →
      ∃ g ∈ L, ∀ m n, diagram ((2 ^ v) ^ e * m + r) ((2 ^ v) ^ e * n + s) = g m n)
    {e1 e2 K p N : Nat} (hK : (2 ^ v) ^ e1 = 2 ^ K) (hKp : (2 ^ v) ^ e2 = 2 ^ K * 2 ^ p)
    (hlev : ∀ g, g ∈ L → Level (2 ^ v) diagram e2 g → Level (2 ^ v) diagram e1 g)
    (hKN : K ≤ N)
    (core : ∀ n, N ≤ n → 2 ^ K ≤ Rule30ConeCube.d n ∧ 2 ^ K * 2 ^ p ≤ Rule30ConeCube.d (n + p) ∧
      Rule30ConeCube.d (n + p) / (2 ^ K * 2 ^ p) = Rule30ConeCube.d n / 2 ^ K)
    {n0 : Nat} (hn0 : N ≤ n0) :
    ∃ j1 j2, j1 < j2 ∧ ∀ i,
      Rule30ConeCube.d (n0 + j1 * p + i * p + p) + 2 ^ p * Rule30ConeCube.d (n0 + j2 * p + i * p) =
        Rule30ConeCube.d (n0 + j2 * p + i * p + p) +
          2 ^ p * Rule30ConeCube.d (n0 + j1 * p + i * p) := by
  classical
  have stp : ∀ n n', N ≤ n → N ≤ n' →
      (∀ g, g ∈ L → Level (2 ^ v) diagram e1 g →
        g (2 ^ (n - K)) (Rule30ConeCube.d n / 2 ^ K) =
          g (2 ^ (n' - K)) (Rule30ConeCube.d n' / 2 ^ K)) →
      (Rule30ConeCube.d (n + p) + 2 ^ p * Rule30ConeCube.d n' =
          Rule30ConeCube.d (n' + p) + 2 ^ p * Rule30ConeCube.d n) ∧
        ∀ g, g ∈ L → Level (2 ^ v) diagram e1 g →
          g (2 ^ (n + p - K)) (Rule30ConeCube.d (n + p) / 2 ^ K) =
            g (2 ^ (n' + p - K)) (Rule30ConeCube.d (n' + p) / 2 ^ K) := by
    intro n n' hn hn' hag
    obtain ⟨a1, a2, a3⟩ := core n hn
    obtain ⟨b1, b2, b3⟩ := core n' hn'
    exact agree_step hL hK hKp hlev (by omega) (by omega) a1 b1 a2 b2 a3 b3 hag
  obtain ⟨j1, j2, hj, _, he⟩ := subset_pigeon L.length (fun j i => decide (∃ g, L[i]? = some g ∧
    Level (2 ^ v) diagram e1 g ∧
      g (2 ^ (n0 + j * p - K)) (Rule30ConeCube.d (n0 + j * p) / 2 ^ K) = true))
  have hag0 : ∀ g, g ∈ L → Level (2 ^ v) diagram e1 g →
      g (2 ^ (n0 + j1 * p - K)) (Rule30ConeCube.d (n0 + j1 * p) / 2 ^ K) =
        g (2 ^ (n0 + j2 * p - K)) (Rule30ConeCube.d (n0 + j2 * p) / 2 ^ K) := by
    intro g hgL hlv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hgL
    obtain ⟨hil, _⟩ := List.getElem?_eq_some_iff.1 hi
    have hiff := decide_eq_decide.1 (he i hil)
    cases hx : g (2 ^ (n0 + j1 * p - K)) (Rule30ConeCube.d (n0 + j1 * p) / 2 ^ K) with
    | true =>
      obtain ⟨g', hg', _, ht⟩ := hiff.1 ⟨g, hi, hlv, hx⟩
      rw [hi] at hg'
      cases Option.some.inj hg'
      exact ht.symm
    | false =>
      cases hy : g (2 ^ (n0 + j2 * p - K)) (Rule30ConeCube.d (n0 + j2 * p) / 2 ^ K) with
      | false => rfl
      | true =>
        obtain ⟨g', hg', _, ht⟩ := hiff.2 ⟨g, hi, hlv, hy⟩
        rw [hi] at hg'
        cases Option.some.inj hg'
        rw [hx] at ht
        exact absurd ht (by decide)
  have hall : ∀ i, ∀ g, g ∈ L → Level (2 ^ v) diagram e1 g →
      g (2 ^ (n0 + j1 * p + i * p - K)) (Rule30ConeCube.d (n0 + j1 * p + i * p) / 2 ^ K) =
        g (2 ^ (n0 + j2 * p + i * p - K)) (Rule30ConeCube.d (n0 + j2 * p + i * p) / 2 ^ K) := by
    intro i
    induction i with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero]
      exact hag0
    | succ i ih =>
      have e1' : n0 + j1 * p + (i + 1) * p = n0 + j1 * p + i * p + p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have e2' : n0 + j2 * p + (i + 1) * p = n0 + j2 * p + i * p + p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [e1', e2']
      exact (stp _ _ (by omega) (by omega) ih).2
  exact ⟨j1, j2, hj, fun i => (stp _ _ (by omega) (by omega) (hall i)).1⟩

/-- **A finite kernel makes the doubling error eventually periodic.** If the diagram has a finite
`2^v`-kernel, `v ≥ 1`, there are `p ≥ 1` and `N` such that for every `n0 ≥ N` there are `j1 < j2`
with `d (n + p) - 2^p d n = d (n' + p) - 2^p d n'` for `n = n0 + (j1 + i) p`,
`n' = n0 + (j2 + i) p` and every `i`: along `n0 + j p` the error `d (n + p) - 2^p d n` is periodic
in `j` from `j1` on, with the period `j2 - j1`. -/
theorem doubling_error_periodic_of_finiteKernel {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) :
    ∃ p N, 1 ≤ p ∧ ∀ n0, N ≤ n0 → ∃ j1 j2, j1 < j2 ∧ ∀ i,
      Rule30ConeCube.d (n0 + j1 * p + i * p + p) + 2 ^ p * Rule30ConeCube.d (n0 + j2 * p + i * p) =
        Rule30ConeCube.d (n0 + j2 * p + i * p + p) +
          2 ^ p * Rule30ConeCube.d (n0 + j1 * p + i * p) := by
  obtain ⟨E, hE⟩ := two_pow_le_d_of_finiteKernel_two_pow hv h
  obtain ⟨L, hL⟩ := h
  obtain ⟨e1, e2, h12, _, hlev⟩ := levels_equal (2 ^ v) diagram L
  have hrep := same_blocks_of_levels (Nat.two_pow_pos v) hL hlev
  have hK : (2 ^ v) ^ e1 = 2 ^ (v * e1) := (Nat.pow_mul 2 v e1).symm
  have t0 : e1 + (e2 - e1) = e2 := by omega
  have hKp : (2 ^ v) ^ e2 = 2 ^ (v * e1) * 2 ^ (v * (e2 - e1)) := by
    rw [← Nat.pow_add, ← Nat.mul_add, t0]
    exact (Nat.pow_mul 2 v e2).symm
  have core : ∀ n, v * e1 + E ≤ n → 2 ^ (v * e1) ≤ Rule30ConeCube.d n ∧
      2 ^ (v * e1) * 2 ^ (v * (e2 - e1)) ≤ Rule30ConeCube.d (n + v * (e2 - e1)) ∧
      Rule30ConeCube.d (n + v * (e2 - e1)) / (2 ^ (v * e1) * 2 ^ (v * (e2 - e1))) =
        Rule30ConeCube.d n / 2 ^ (v * e1) := by
    intro n hn
    have h3 := leading_digits_of_blocks hE h12 hrep hn
    rwa [Nat.pow_add] at h3
  exact ⟨v * (e2 - e1), v * e1 + E, Nat.mul_pos (by omega) (by omega), fun n0 hn0 =>
    doubling_error_periodic_of_levels hL hK hKp (fun g hg hl => (hlev g hg).2 hl)
      (Nat.le_add_right _ _) core hn0⟩

/-- The same for an automaton in a base `2^v`. -/
theorem doubling_error_periodic_of_isAutomatic2D {v : Nat} (hv : 1 ≤ v)
    (h : IsAutomatic2D (2 ^ v) diagram) :
    ∃ p N, 1 ≤ p ∧ ∀ n0, N ≤ n0 → ∃ j1 j2, j1 < j2 ∧ ∀ i,
      Rule30ConeCube.d (n0 + j1 * p + i * p + p) + 2 ^ p * Rule30ConeCube.d (n0 + j2 * p + i * p) =
        Rule30ConeCube.d (n0 + j2 * p + i * p + p) +
          2 ^ p * Rule30ConeCube.d (n0 + j1 * p + i * p) :=
  doubling_error_periodic_of_finiteKernel hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) h)

/-- **A criterion by the doubling error.** If for all `p ≥ 1` and `N` some `n0 ≥ N` is such that
the error `d (n + p) - 2^p d n` along `n = n0 + j p` is not periodic in `j` from any `j1` on with
any period `j2 - j1`, then the diagram has no finite kernel in any base `2^v`, `v ≥ 1`. -/
theorem not_finiteKernel_two_pow_of_aperiodic_error
    (h : ∀ p N, 1 ≤ p → ∃ n0, N ≤ n0 ∧ ∀ j1 j2, j1 < j2 → ∃ i,
      Rule30ConeCube.d (n0 + j1 * p + i * p + p) + 2 ^ p * Rule30ConeCube.d (n0 + j2 * p + i * p) ≠
        Rule30ConeCube.d (n0 + j2 * p + i * p + p) + 2 ^ p * Rule30ConeCube.d (n0 + j1 * p + i * p))
    {v : Nat} (hv : 1 ≤ v) : ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨p, N, hp, hall⟩ := doubling_error_periodic_of_finiteKernel hv hK
  obtain ⟨n0, hn0, hne⟩ := h p N hp
  obtain ⟨j1, j2, hj, heq⟩ := hall n0 hn0
  obtain ⟨i, hi⟩ := hne j1 j2 hj
  exact hi (heq i)

/-- The same for an automaton in a base `2^v`. -/
theorem not_isAutomatic2D_two_pow_of_aperiodic_error
    (h : ∀ p N, 1 ≤ p → ∃ n0, N ≤ n0 ∧ ∀ j1 j2, j1 < j2 → ∃ i,
      Rule30ConeCube.d (n0 + j1 * p + i * p + p) + 2 ^ p * Rule30ConeCube.d (n0 + j2 * p + i * p) ≠
        Rule30ConeCube.d (n0 + j2 * p + i * p + p) + 2 ^ p * Rule30ConeCube.d (n0 + j1 * p + i * p))
    {v : Nat} (hv : 1 ≤ v) : ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_aperiodic_error h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

/-- **A finite kernel makes the parity of the doubling depths eventually periodic.** If the
diagram has a finite `2^v`-kernel, `v ≥ 1`, there are `p ≥ 1` and `N` such that for every `n0 ≥ N`
there are `j1 < j2` with `d (n0 + (j1 + i) p + p)` and `d (n0 + (j2 + i) p + p)` of the same
parity for every `i`. -/
theorem parity_periodic_of_finiteKernel {v : Nat} (hv : 1 ≤ v)
    (h : FiniteKernel (2 ^ v) diagram) :
    ∃ p N, 1 ≤ p ∧ ∀ n0, N ≤ n0 → ∃ j1 j2, j1 < j2 ∧ ∀ i,
      Rule30ConeCube.d (n0 + j1 * p + i * p + p) % 2 =
        Rule30ConeCube.d (n0 + j2 * p + i * p + p) % 2 := by
  obtain ⟨p, N, hp, hall⟩ := doubling_error_periodic_of_finiteKernel hv h
  refine ⟨p, N, hp, fun n0 hn0 => ?_⟩
  obtain ⟨j1, j2, hj, heq⟩ := hall n0 hn0
  refine ⟨j1, j2, hj, fun i => ?_⟩
  have h1 := heq i
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e : ∀ z, 2 ^ (k + 1) * z = 2 * (2 ^ k * z) := fun z => by
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
  rw [e, e] at h1
  omega

/-- **A criterion by the parity of the doubling depths.** If for all `p ≥ 1` and `N` some
`n0 ≥ N` is such that the parity of `d (n0 + j p + p)` is not periodic in `j` from any `j1` on
with any period `j2 - j1`, then the diagram has no finite kernel in any base `2^v`, `v ≥ 1`. -/
theorem not_finiteKernel_two_pow_of_aperiodic_parity
    (h : ∀ p N, 1 ≤ p → ∃ n0, N ≤ n0 ∧ ∀ j1 j2, j1 < j2 → ∃ i,
      Rule30ConeCube.d (n0 + j1 * p + i * p + p) % 2 ≠
        Rule30ConeCube.d (n0 + j2 * p + i * p + p) % 2)
    {v : Nat} (hv : 1 ≤ v) : ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨p, N, hp, hall⟩ := parity_periodic_of_finiteKernel hv hK
  obtain ⟨n0, hn0, hne⟩ := h p N hp
  obtain ⟨j1, j2, hj, heq⟩ := hall n0 hn0
  obtain ⟨i, hi⟩ := hne j1 j2 hj
  exact hi (heq i)

/-- The same for an automaton in a base `2^v`. -/
theorem not_isAutomatic2D_two_pow_of_aperiodic_parity
    (h : ∀ p N, 1 ≤ p → ∃ n0, N ≤ n0 ∧ ∀ j1 j2, j1 < j2 → ∃ i,
      Rule30ConeCube.d (n0 + j1 * p + i * p + p) % 2 ≠
        Rule30ConeCube.d (n0 + j2 * p + i * p + p) % 2)
    {v : Nat} (hv : 1 ≤ v) : ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_aperiodic_parity h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

end Rule30KernelDepthCeiling
end Ruliology.CellularAutomata
