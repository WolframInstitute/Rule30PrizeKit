module

public import Ruliology.CellularAutomata.Rule30DiagonalRuns
public import Ruliology.CellularAutomata.Rule30DiagramAutomaticity
public import Ruliology.CellularAutomata.Rule30LeftUnbounded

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

**Proof.** For the transfer put `M = b^e` and fix one row block `n` past the time at which the
diagonals have settled. As `D i t = diagram t (2t - i)`, for `i = M m + a` with `a < M` each of the
values `D i (M n + β)` and `D (i + 1) (M n + β)`, `β < M`, is `g n (2n - m - 1 + c)` for a kernel
element `g` and a `c ≤ 2` that depend only on `a`, `β` and the choice of the diagonal
(`read_block`). So `a` and `3k` bits determine the pair on one period, hence from then on. The
`l + 1` pairs are distinct (`left_pairs_distinct`), which gives the bound by
`Rule30LeftUnbounded.pigeonhole`. For the corollary, the greatest common divisor of `Q` with the
period `2^l` (`Rule30Diagonals.D_periodic`) is a power of two and a common period, and its exponent
is rounded up to a multiple of `v`.

**Scope.** This does not prove that the diagram is not 2-automatic; it reduces that to a statement
about the periods of the left diagonals, which is open. Nothing is claimed about the center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30LeftKernelTransfer

set_option autoImplicit false

open Rule30Diagonals Rule30LeftReset Rule30LeftUnbounded Rule30DiagramAutomaticity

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

/-! ### Reading a left diagonal in the diagram -/

/-- The left diagonal `i` at time `t` is the diagram at depth `2t - i` from the right edge. -/
private theorem D_eq_diagram {i t : Nat} (h : i ≤ 2 * t) : D i t = diagram t (2 * t - i) :=
  cell_congr (by omega)

private theorem depth_split {M n m β a u Z c s : Nat} (h1 : 2 * n = m + 1 + Z)
    (h2 : 2 * β + M = M * c + s + (a + u)) :
    M * m + a + u ≤ 2 * (M * n + β) ∧
      2 * (M * n + β) - (M * m + a + u) = M * (Z + c) + s := by
  have h3 : 2 * (M * n) = M * m + M + M * Z := by
    rw [Nat.mul_left_comm, h1, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_add M Z c]
  omega

/-- The `y`-th bit read from the list: entry `y / 3` at column `z + y % 3`. -/
private def bits (L : List (Nat → Nat → Bool)) (n z : Nat) (y : Nat) : Bool :=
  L.getD (y / 3) (fun _ _ => false) n (z + y % 3)

/-- At phase `β` of row block `n`, the diagonal `M m + a + u` shows one of `3 |L|` bits, whose
place `y` does not depend on `m`. -/
private theorem read_block {M n l a u β : Nat} {L : List (Nat → Nat → Bool)} (hM : 0 < M)
    (hL : ∀ r s, r < M → s < M → ∃ g ∈ L, ∀ m n, diagram (M * m + r) (M * n + s) = g m n)
    (hn : l + 1 ≤ n) (ha : a < M) (hu : u ≤ 1) (hβ : β < M) :
    ∃ y, y < 3 * L.length ∧ ∀ m, m ≤ l →
      D (M * m + a + u) (M * n + β) = bits L n (2 * n - m - 1) y := by
  have e1 := Nat.div_add_mod (2 * β + M - (a + u)) M
  have e2 := Nat.mod_lt (2 * β + M - (a + u)) hM
  have e3 : (2 * β + M - (a + u)) / M < 3 := by
    rw [Nat.div_lt_iff_lt_mul hM]
    omega
  generalize (2 * β + M - (a + u)) / M = c at e1 e3
  generalize (2 * β + M - (a + u)) % M = s at e1 e2
  obtain ⟨g, hg, hgg⟩ := hL β s hβ e2
  obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.1 hg
  refine ⟨3 * x + c, by omega, fun m hm => ?_⟩
  obtain ⟨h3, h4⟩ := depth_split (M := M) (n := n) (m := m) (β := β) (a := a) (u := u)
    (Z := 2 * n - m - 1) (c := c) (s := s) (by omega) (by omega)
  rw [D_eq_diagram h3, h4, hgg]
  unfold bits
  rw [show (3 * x + c) / 3 = x by omega, show (3 * x + c) % 3 = c by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]

/-! ### The transfer -/

private theorem transfer_block {M l : Nat} {L : List (Nat → Nat → Bool)} (hM : 0 < M)
    (hL : ∀ r s, r < M → s < M → ∃ g ∈ L, ∀ m n, diagram (M * m + r) (M * n + s) = g m n)
    (hP : ∀ i, i ≤ l + 1 → EvPer (D i) M) : l + 1 ≤ 2 ^ (3 * L.length) * M := by
  obtain ⟨T, _, hT⟩ := common_threshold (l + 1) hP
  obtain ⟨n, hn⟩ : ∃ n, n = T + l + 1 := ⟨_, rfl⟩
  have hMn : n ≤ M * n := Nat.le_mul_of_pos_left n hM
  -- from the first period after `M n` to all later times
  have ext : ∀ i, i ≤ l + 1 → ∀ t, M * n ≤ t → D i t = D i (M * n + (t - M * n) % M) := by
    intro i hi t ht
    have e1 := Nat.div_add_mod (t - M * n) M
    rw [Nat.mul_comm] at e1
    have e2 := periodic_iter (hT i hi) ((t - M * n) / M) (M * n + (t - M * n) % M) (by omega)
    rw [← e2]
    congr 1
    omega
  -- the code of a diagonal: its residue and the `3 |L|` bits of its block
  let cd : Nat → Nat := fun i =>
    code (bits L n (2 * n - i / M - 1)) (3 * L.length)
  refine pigeonhole (2 ^ (3 * L.length) * M) (l + 1)
    (fun i => M * cd i + i % M) ?_ ?_
  · intro i _
    have h1 : cd i + 1 ≤ 2 ^ (3 * L.length) := code_lt _ _
    have h2 := Nat.mul_le_mul_left M h1
    have h3 := Nat.mod_lt i hM
    rw [Nat.mul_add, Nat.mul_one] at h2
    rw [Nat.mul_comm (2 ^ (3 * L.length)) M]
    show M * cd i + i % M < _
    omega
  · intro i j hi hj hij
    have hij' : M * cd i + i % M = M * cd j + j % M := hij
    have hmod : i % M = j % M := by
      have h := congrArg (· % M) hij'
      simpa [Nat.mul_add_mod] using h
    have hcd : cd i = cd j := by
      rw [hmod] at hij'
      exact Nat.eq_of_mul_eq_mul_left hM (by omega)
    have hbits := code_inj _ _ _ hcd
    have same : ∀ u, u ≤ 1 → ∀ t, M * n ≤ t → D (i + u) t = D (j + u) t := by
      intro u hu t ht
      have hβ := Nat.mod_lt (t - M * n) hM
      obtain ⟨y, hy, h⟩ := read_block (l := l) (n := n) hM hL (by omega) (Nat.mod_lt i hM) hu hβ
      have qi := h (i / M) (Nat.le_trans (Nat.div_le_self _ _) (by omega))
      have qj := h (j / M) (Nat.le_trans (Nat.div_le_self _ _) (by omega))
      rw [Nat.div_add_mod] at qi
      rw [hmod, Nat.div_add_mod] at qj
      rw [ext (i + u) (by omega) t ht, ext (j + u) (by omega) t ht, qi, qj]
      exact hbits y hy
    exact left_pairs_distinct ⟨M * n, fun t ht => ⟨same 0 (by omega) t ht, same 1 (by omega) t ht⟩⟩

/-- **Left transfer.** If a list of at most `k` functions contains the `b`-kernel of the diagram
(`hL` is the property of the list in `FiniteKernel b diagram`) and the left diagonals
`D 0, …, D (l + 1)` have the eventual period `b^e`, then `l + 1 ≤ 2^(3k) * b^e`. -/
theorem left_transfer {b k e l : Nat} (hb : 0 < b) {L : List (Nat → Nat → Bool)}
    (hk : L.length ≤ k)
    (hL : ∀ e r s, r < b ^ e → s < b ^ e →
      ∃ g ∈ L, ∀ m n, diagram (b ^ e * m + r) (b ^ e * n + s) = g m n)
    (hP : ∀ i, i ≤ l + 1 → EvPer (D i) (b ^ e)) : l + 1 ≤ 2 ^ (3 * k) * b ^ e :=
  Nat.le_trans (transfer_block (Nat.pow_pos hb) (hL e) hP)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 hk)))

/-- **A finite kernel makes the depth at most linear in the period**: one `C` gives
`l + 1 ≤ C * b^e` whenever `D 0, …, D (l + 1)` have the eventual period `b^e`. -/
theorem linear_depth_of_finiteKernel {b : Nat} (hb : 0 < b) (h : FiniteKernel b diagram) :
    ∃ C, ∀ e l, (∀ i, i ≤ l + 1 → EvPer (D i) (b ^ e)) → l + 1 ≤ C * b ^ e := by
  obtain ⟨L, hL⟩ := h
  exact ⟨2 ^ (3 * L.length), fun _ _ hP => left_transfer hb (Nat.le_refl _) hL hP⟩

/-! ### Bases that are powers of two -/

/-- `Rule30RightPeriods.PerF.gcd` for eventual periods. -/
theorem evPer_gcd {f : Nat → Bool} {p q : Nat} (hp : EvPer f p) (hq : EvPer f q) :
    EvPer f (Nat.gcd p q) := by
  obtain ⟨T, hT⟩ := hp
  obtain ⟨T', hT'⟩ := hq
  have h := Rule30RightPeriods.PerF.gcd (f := fun t => f (T + T' + t)) p q
    (fun t => by
      show f (T + T' + (t + p)) = f (T + T' + t)
      rw [← Nat.add_assoc]; exact hT _ (by omega))
    (fun t => by
      show f (T + T' + (t + q)) = f (T + T' + t)
      rw [← Nat.add_assoc]; exact hT' _ (by omega))
  refine ⟨T + T', fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = T + T' + s := ⟨t - (T + T'), by omega⟩
  rw [Nat.add_assoc]
  exact h s

/-- **Sublinear left periods exclude a finite kernel in every base `2^v`.** The hypothesis `h`,
common eventual periods of `D 0, …, D l` that are `o(l)` along a subsequence, is open. -/
theorem not_finiteKernel_two_pow_of_left_periods
    (h : ∀ C, ∃ l Q, 0 < Q ∧ (∀ i, i ≤ l → EvPer (D i) Q) ∧ C * Q < l) {v : Nat} (hv : 1 ≤ v) :
    ¬ FiniteKernel (2 ^ v) diagram := by
  intro hK
  obtain ⟨C, hC⟩ := linear_depth_of_finiteKernel (Nat.two_pow_pos v) hK
  obtain ⟨l, Q, hQ, hP, hl⟩ := h (C * 2 ^ v)
  obtain ⟨N, _, hN⟩ := Rule30DiagonalRuns.dvd_two_pow l _ (Nat.gcd_dvd_right Q (2 ^ l))
  have hle : 2 ^ N ≤ Q := hN ▸ Nat.gcd_le_left _ hQ
  -- the exponent `N` rounded up to a multiple of `v`
  obtain ⟨e, he1, he2⟩ : ∃ e, N ≤ v * e ∧ v * e ≤ N + v := by
    have h1 := Nat.div_add_mod N v
    have h2 := Nat.mod_lt N hv
    exact ⟨N / v + 1, by rw [Nat.mul_add]; omega, by rw [Nat.mul_add]; omega⟩
  have hper : ∀ i, i ≤ l → EvPer (D i) ((2 ^ v) ^ e) := by
    intro i hi
    have h2 : EvPer (D i) (2 ^ l) :=
      EvPer.of_dvd (D_periodic i) (Nat.pow_dvd_pow 2 hi)
    have h3 := evPer_gcd (hP i hi) h2
    rw [hN] at h3
    rw [← Nat.pow_mul]
    exact EvPer.of_dvd h3 (Nat.pow_dvd_pow 2 he1)
  have h5 := hC e (l - 1) (fun i hi => hper i (by omega))
  have h4 : (2 ^ v) ^ e ≤ 2 ^ v * Q := by
    rw [← Nat.pow_mul]
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide) he2) ?_
    rw [Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hle
  have h6 := Nat.mul_le_mul_left C h4
  rw [← Nat.mul_assoc] at h6
  omega

/-- Under the same open hypothesis the diagram is not `2^v`-automatic. -/
theorem not_isAutomatic2D_two_pow_of_left_periods
    (h : ∀ C, ∃ l Q, 0 < Q ∧ (∀ i, i ≤ l → EvPer (D i) Q) ∧ C * Q < l) {v : Nat} (hv : 1 ≤ v) :
    ¬ IsAutomatic2D (2 ^ v) diagram := fun hA =>
  not_finiteKernel_two_pow_of_left_periods h hv
    (finiteKernel_of_isAutomatic2D (two_le_two_pow hv) hA)

end Rule30LeftKernelTransfer
end Ruliology.CellularAutomata
