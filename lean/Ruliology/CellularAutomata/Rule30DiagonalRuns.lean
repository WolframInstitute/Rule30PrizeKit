module

public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# Rule 30: the runs of the right diagonals

`R j t = cell t (t - j)` is the `j`-th diagonal from the right edge of the single seed.
`Rule30RightPeriods` gives its periods: `R j` has least period `2^(e_j)`, and `e_j - e_(j-1)` is
`0` or `1`. This module describes the runs of `R j`, of either color. Write `Const j a L` for
"`R j` is constant on the `L` times from `a`".

* `max_run_iff`: **for `j ≥ 3`, the runs of length `⌈j / 2⌉` start exactly at the multiples of
  `2^(e_(j-1))`**, the period of the diagonal before: `Const j a ⌈j / 2⌉ ↔ 2^(e_(j-1)) ∣ a`.
  No run is longer (`const_le`), so the longest runs of a diagonal are the copies of its initial
  white run (`initial_run`, `initial_run_ends`), one per period of the diagonals to its right, and
  every other run is shorter.
* `per_of_const`: the start of such a run is a period of every diagonal before `j`. This is
  `Rule30RightPeriods.halve` with "diagonal `j` has period `a`" weakened to "diagonal `j` is
  constant for `⌈j / 2⌉` steps from `a`".
* `black_max_run_iff`, `black_max_run_iff_doubles`: **diagonal `j ≥ 3` has a black run of length
  `⌈j / 2⌉` iff its period doubles**, `e_j = e_(j-1) + 1`. On a diagonal whose period does not
  double, every run of that length is white and every black run is shorter (`black_run_lt`).

Already in the catalog: the bound `const_le` is `Rule30EdgeClock.flip_bound_from`, there for every
code with a black edge and attained by the seed (`seed_at_bound`); it is proved again here on `R`
in a few lines. The color of the run at `2^(e_(j-1)) u` (`value_at_mul`) is
`Rule30RightPeriods.R_mul_pow_leastExp_of_succ` when the period doubles. What is added is where
the bound is attained.

For `j = 2` the first statement fails: `R 2 = R 1` alternates, so its runs of length `1` start
at every time, and `2^(e_1) = 2`.

**Proof.** `R (j+2) (t+1) = R (j+2) t xor (R (j+1) t || R j t)`, so where diagonal `j + 2` is
constant its two inputs are white one step less long (`Z_of_const`). Descending two diagonals at
a time (`Rule30RightPeriods.Z_iter`) reaches the black diagonal `0` or the alternating diagonal
`1` if the run is longer than `⌈j / 2⌉`. If it has that length, the descent is the white strip
of `Rule30RightPeriods.halve_of_Z`, which makes the start `a` a period of every diagonal before
`j`; a period of a diagonal is a multiple of its least period `2^e` (`pow_dvd_of_per`).
Conversely, at a multiple of a period of diagonals `j - 1` and `j - 2` the inputs of diagonal `j`
repeat their white initial values (`const_of_per`).

None of this reaches the center column `c(t) = R t t`.

That a black run as long as the initial white run occurs exactly on the diagonals where the
period doubles is from Trevor Cappallo's notes of 2022. Proof and formalization by Trevor Cappallo
with Claude (Anthropic), November 2026.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30DiagonalRuns

open Rule30Jen Rule30Diagonals Rule30RightPeriods

/-- Diagonal `j` is constant on the `L` times from `a`. -/
def Const (j a L : Nat) : Prop := ∀ s, s < L → R j (a + s) = R j a

theorem Const.mono {j a L L' : Nat} (h : Const j a L) (hL : L' ≤ L) : Const j a L' :=
  fun s hs => h s (by omega)

/-- Where diagonal `j + 2` is constant, its two inputs are white one step less long. -/
theorem Z_of_const {j a L : Nat} (h : Const (j + 2) a (L + 1)) : Z a j L := by
  intro t ht
  have s := R_step j (a + t)
  rw [show a + t + 1 = a + (t + 1) by omega, h (t + 1) (by omega), h t (by omega)] at s
  show R j (a + t) = false ∧ R (j + 1) (a + t) = false
  revert s; cases R j (a + t) <;> cases R (j + 1) (a + t) <;> cases R (j + 2) a <;> simp

/-- **No run of diagonal `j ≥ 1` is longer than `⌈j / 2⌉`.** -/
theorem const_le {j a L : Nat} (hj : 1 ≤ j) (h : Const j a L) : L ≤ (j + 1) / 2 := by
  refine Nat.le_of_not_lt fun hlt => ?_
  rcases j with _ | _ | j
  · omega
  · have h1 := h 1 (by omega)
    rw [R_one_succ] at h1
    revert h1; cases R 1 a <;> simp
  · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hz : Z a j L' := Z_of_const h
    rcases Nat.mod_two_eq_zero_or_one j with hp | hp
    · have hz' : Z a (0 + 2 * (j / 2)) (1 + j / 2) := by
        rw [show 0 + 2 * (j / 2) = j by omega]
        exact Z_mono hz (by omega)
      have h0 := ((Z_iter _ hz') 0 (by omega)).1
      rw [R_zero] at h0
      exact absurd h0 (by decide)
    · have hz' : Z a (1 + 2 * (j / 2)) (2 + j / 2) := by
        rw [show 1 + 2 * (j / 2) = j by omega]
        exact Z_mono hz (by omega)
      have h0 := ((Z_iter _ hz') 0 (by omega)).1
      have h1 := ((Z_iter _ hz') 1 (by omega)).1
      rw [Nat.add_zero] at h0
      rw [R_one_succ, h0] at h1
      exact absurd h1 (by decide)

/-- The initial white run of diagonal `j` has length at least `⌈j / 2⌉`. -/
theorem initial_run (j : Nat) : Const j 0 ((j + 1) / 2) := by
  intro s hs
  rw [Nat.zero_add]
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · rfl
  · rw [R_lt (show 2 * s < j by omega), R_lt (show 2 * 0 < j by omega)]

/-- The initial white run of diagonal `j ≥ 1` ends at time `⌈j / 2⌉`. -/
theorem initial_run_ends {j : Nat} (hj : 1 ≤ j) :
    R j 0 = false ∧ R j ((j + 1) / 2) = true :=
  ⟨R_init hj, R_half hj⟩

/-- At a multiple of a period of diagonals `j + 1` and `j`, diagonal `j + 2` is constant for
`⌈(j + 2) / 2⌉` steps. -/
theorem const_of_per {j H : Nat} (h : Per (j + 1) H) (u : Nat) :
    Const (j + 2) (u * H) ((j + 3) / 2) := by
  have hj : Per j H := per_mono h
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    have e1 : R (j + 1) (u * H + s) = false := by
      rw [show u * H + s = s + u * H by omega, h.mul u s]
      exact R_lt (by omega)
    have e0 : R j (u * H + s) = false := by
      rw [show u * H + s = s + u * H by omega, hj.mul u s]
      exact R_lt (by omega)
    rw [show u * H + (s + 1) = u * H + s + 1 by omega, R_step, ih (by omega), e1, e0]
    cases R (j + 2) (u * H) <;> rfl

/-- The start of a run of length `⌈(n + 3) / 2⌉` of diagonal `n + 3` is a period of every
diagonal before it. -/
theorem per_of_const {n a : Nat} (h : Const (n + 3) a ((n + 4) / 2)) :
    ∀ i, i ≤ n + 2 → Per i a := by
  have h' : Const (n + 1 + 2) a ((n + 2) / 2 + 1) := by
    rw [show (n + 2) / 2 + 1 = (n + 4) / 2 by omega]
    exact h
  exact halve_of_Z (Z_of_const h')

theorem dvd_two_pow : ∀ k d, d ∣ 2 ^ k → ∃ w, w ≤ k ∧ d = 2 ^ w
  | 0, d, h => ⟨0, Nat.le_refl 0, Nat.eq_one_of_dvd_one h⟩
  | k + 1, d, h => by
    rcases dvd_two_pow_succ h with h1 | h1
    · exact ⟨k + 1, Nat.le_refl _, h1⟩
    · obtain ⟨w, hw, hd⟩ := dvd_two_pow k d h1
      exact ⟨w, by omega, hd⟩

/-- A period of diagonal `j` is a multiple of its least period `2^e`. -/
theorem pow_dvd_of_per {j e a : Nat} (he : IsE j e) (h : Per j a) : 2 ^ e ∣ a := by
  have hg : Per j (Nat.gcd a (2 ^ e)) := PerF.gcd a (2 ^ e) h he.1
  obtain ⟨w, hw, hgw⟩ := dvd_two_pow e _ (Nat.gcd_dvd_right a (2 ^ e))
  rw [hgw] at hg
  have hew : e ≤ w := he.le hg
  have hwe : w = e := by omega
  rw [hwe] at hgw
  rw [← hgw]
  exact Nat.gcd_dvd_left a (2 ^ e)

/-- **The longest runs of diagonal `j ≥ 3` start exactly at the multiples of the period of
diagonal `j - 1`.** -/
theorem max_run_iff {n e : Nat} (he : IsE (n + 2) e) (a : Nat) :
    Const (n + 3) a ((n + 4) / 2) ↔ 2 ^ e ∣ a := by
  constructor
  · intro h
    exact pow_dvd_of_per he (per_of_const h (n + 2) (Nat.le_refl _))
  · rintro ⟨u, rfl⟩
    have h := const_of_per (j := n + 1) he.1 u
    rwa [Nat.mul_comm] at h

/-- Diagonal `j + 1` at the multiples of a period `H` of diagonal `j`: black iff the multiple is
odd and the cell at time `H` is black. -/
theorem value_at_mul {j H : Nat} (h : Per j H) :
    ∀ u, R (j + 1) (u * H) = (R (j + 1) H && (u % 2 == 1))
  | 0 => by
    rw [Nat.zero_mul, R_init (by omega)]
    simp
  | u + 1 => by
    rw [Nat.succ_mul, shift_formula h, value_at_mul h u]
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu
    · have hu' : (u + 1) % 2 = 1 := by omega
      cases R (j + 1) H <;> simp [hu, hu']
    · have hu' : (u + 1) % 2 = 0 := by omega
      cases R (j + 1) H <;> simp [hu, hu']

/-- **Diagonal `j ≥ 3` has a black run of length `⌈j / 2⌉` iff it does not keep the period of
diagonal `j - 1`.** -/
theorem black_max_run_iff {n e : Nat} (he : IsE (n + 2) e) :
    (∃ a, Const (n + 3) a ((n + 4) / 2) ∧ R (n + 3) a = true) ↔ ¬ Per (n + 3) (2 ^ e) := by
  constructor
  · rintro ⟨a, ha, hb⟩ hp
    obtain ⟨u, rfl⟩ := (max_run_iff he a).1 ha
    have h0 := hp.mul u 0
    rw [Nat.zero_add, R_init (by omega), Nat.mul_comm] at h0
    rw [h0] at hb
    exact absurd hb (by decide)
  · intro hn
    refine ⟨2 ^ e, (max_run_iff he _).2 (Nat.dvd_refl _), ?_⟩
    cases hb : R (n + 3) (2 ^ e)
    · exact absurd ((per_succ_iff he.1).2 hb) hn
    · rfl

/-- **Diagonal `j ≥ 3` has a black run of length `⌈j / 2⌉` iff its period doubles.** -/
theorem black_max_run_iff_doubles {n e : Nat} (he : IsE (n + 2) e) :
    (∃ a, Const (n + 3) a ((n + 4) / 2) ∧ R (n + 3) a = true) ↔ IsE (n + 3) (e + 1) := by
  rw [black_max_run_iff he]
  constructor
  · intro hn
    refine ⟨per_step he.1, fun k hk hp => hn (Per.pow_mono hp (by omega))⟩
  · intro h
    exact h.2 e (by omega)

/-- On a diagonal `j ≥ 3` whose period does not double, every black run is shorter than
`⌈j / 2⌉`. -/
theorem black_run_lt {n e : Nat} (he : IsE (n + 2) e) (hp : Per (n + 3) (2 ^ e)) {a L : Nat}
    (h : Const (n + 3) a L) (hb : R (n + 3) a = true) : L < (n + 4) / 2 := by
  refine Nat.lt_of_not_le fun hle => ?_
  exact (black_max_run_iff he).1 ⟨a, h.mono hle, hb⟩ hp

end Rule30DiagonalRuns
end Ruliology.CellularAutomata
