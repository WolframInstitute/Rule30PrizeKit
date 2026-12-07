module

public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Quantitative Masked Jen: doubling windows and all-lag logarithmic defect bounds

Qualitative Masked Jen (`Rule30MaskedJen.window_jen`, `Rule30FiniteMaskedJen.window_jen_col`)
shows that an eventually periodic center column forces at least one mismatch between shifted
eastern OR-mask streams `orCol i t = cell t i || cell t (i + 1)`.

This module upgrades that qualitative obstruction to explicit quantitative doubling-window and
logarithmic defect-count lower bounds across all periods and all left-finite initial rows.
The lag conditions differ by regime: the general physical bounds (`universal_doubling_window_defect`,
`universal_all_period_log_lower_bound`, `finite_left_edge_all_period_log_lower_bound`) apply to
every positive multiple `q * P` of a hypothesized eventual period `P`, whereas the period-4
aligned result (`defect_window`, `logarithmic`, `singleton_0111`) covers every positive lag `p`
of the sampled white-phase stream under `AlignedMask`:
- `log_lower_bound_of_doubling_window`: if every `n` forces a lag-`L` mismatch in `[n, 2*n + K)`
  with `K > 0`, then `count u L H ≥ Nat.log2 (1 + H / K)`.
- `universal_doubling_window_defect` and `universal_all_period_log_lower_bound`: for every period
  `P > 0`, onset `T`, multiple `q > 0`, and horizon `H`, a `P`-periodic single-seed center tail
  forces `Nat.log2 (1 + H / (T + q * P))` lag-`q*P` defects in `orCol 0` over `[T, T + H)`.
- `finite_left_edge_all_period_log_lower_bound`: the same universal bound for every initial row
  with a leftmost black cell at `lo` and every column `i ≥ lo`, with allowance
  `T + q * P + (i - lo).toNat`.
- `defect_window`, `logarithmic`, and `singleton_0111`: under the period-4 one-informative-phase
  mask hypothesis `AlignedMask T r c m u`, every positive lag `p` obeys the tighter allowance
  `allowance T p = p + (T + 3) / 4`, specializing directly to the column-`1` white-phase stream
  of any `0111`-periodic single-seed center tail.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30QuantitativeMaskedJen

open Rule30Jen (cell)
open Rule30MaskedJen (orCol window_jen window_jen_col)
open Rule30Realization (evol)

/-- Cumulative count of lag-`p` mismatches `u j ≠ u (j + p)` for `0 ≤ j < h`. -/
def count (u : Nat → Bool) (p : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => count u p h + (u h ^^ u (h + p)).toNat

private theorem count_mono (u : Nat → Bool) (p : Nat) {a b : Nat} (h : a ≤ b) :
    count u p a ≤ count u p b := by
  induction b with
  | zero =>
    have eq : a = 0 := by omega
    exact eq ▸ Nat.le_refl _
  | succ b ih =>
    by_cases fit : a ≤ b
    · have lower := ih fit
      rw [count]
      omega
    · have eq : a = b + 1 := by omega
      exact eq ▸ Nat.le_refl _

private def ticks (K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * ticks K n + K

private theorem ticks_formula (K n : Nat) : ticks K n + K = K * 2 ^ n := by
  induction n with
  | zero => simp [ticks]
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, ← ih, ticks]
    omega

/-- Generic disjoint-doubling interval lower bound: if every `n` forces a mismatch
`u j ≠ u (j + L)` in `[n, 2 * n + K)` with `K > 0`, then `count u L H ≥ Nat.log2 (1 + H / K)`. -/
theorem log_lower_bound_of_doubling_window (u : Nat → Bool) (L K H : Nat) (_hK : 0 < K)
    (hwin : ∀ n, ∃ j, n ≤ j ∧ j < 2 * n + K ∧ u j ≠ u (j + L)) :
    (1 + H / K).log2 ≤ count u L H := by
  have grows (a : Nat) : a ≤ count u L (ticks K a) := by
    induction a with
    | zero => exact Nat.zero_le _
    | succ a ih =>
      obtain ⟨j, prior, later, hit⟩ := hwin (ticks K a)
      have left := count_mono u L prior
      have right := count_mono u L (show j + 1 ≤ ticks K (a + 1) by
        change j + 1 ≤ 2 * ticks K a + K
        omega)
      have bit : (u j ^^ u (j + L)).toNat = 1 := by
        generalize u j = x at hit ⊢
        generalize u (j + L) = y at hit ⊢
        cases x <;> cases y <;> simp_all
      rw [count, bit] at right
      omega
  let a := (1 + H / K).log2
  have nonzero : 1 + H / K ≠ 0 := by
    rw [Nat.add_comm]
    exact Nat.succ_ne_zero _
  have pow : 2 ^ a ≤ 1 + H / K := Nat.log2_self_le nonzero
  have scaled := Nat.mul_le_mul_left K pow
  rw [← ticks_formula, Nat.mul_add, Nat.mul_one] at scaled
  have stops : ticks K a ≤ H :=
    Nat.le_trans (by omega : ticks K a ≤ K * (H / K)) (Nat.mul_div_le H K)
  exact Nat.le_trans (grows a) (count_mono u L stops)

/-- Universal all-period doubling-window lemma for the single-seed center column:
for any period `P > 0`, onset `T`, and multiple `q > 0`, if `cell t 0` is `P`-periodic from `T`
onward, then every offset `n` forces an OR-mask lag-`q*P` defect in `[n, 2 * n + (T + q * P))`. -/
theorem universal_doubling_window_defect (T P q n : Nat) (hP : 0 < P) (hq : 0 < q)
    (hc : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) :
    ∃ j, n ≤ j ∧ j < 2 * n + (T + q * P) ∧
      orCol 0 (T + j) ≠ orCol 0 (T + (j + q * P)) := by
  have hmult : ∀ k t, T ≤ t → cell (t + k * P) 0 = cell t 0 := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      rw [Nat.succ_mul, ← Nat.add_assoc, hc _ (by omega), ih t ht]
  let t₁ := T + n
  let t₂ := T + n + q * P
  have hlt : t₁ < t₂ := by
    have hqp : 0 < q * P := Nat.mul_pos hq hP
    dsimp [t₁, t₂]
    omega
  apply Classical.byContradiction
  intro hnone
  apply window_jen hlt
  · intro s _
    dsimp [t₁, t₂]
    rw [show T + n + q * P + s = (T + n + s) + q * P by omega]
    exact (hmult q (T + n + s) (by omega)).symm
  · intro s hs
    apply Classical.byContradiction
    intro hne
    apply hnone
    refine ⟨n + s, by omega, ?_, ?_⟩
    · dsimp [t₂] at hs; omega
    · rw [show T + (n + s) = t₁ + s by dsimp [t₁]; omega,
          show T + (n + s + q * P) = t₂ + s by dsimp [t₂]; omega]
      exact hne

/-- Universal all-period logarithmic defect lower bound for the single-seed center column:
for every period `P > 0`, onset `T`, multiple `q > 0`, and horizon `H`,
`Nat.log2 (1 + H / (T + q * P)) ≤ count (fun m => orCol 0 (T + m)) (q * P) H`. -/
theorem universal_all_period_log_lower_bound (T P q H : Nat) (hP : 0 < P) (hq : 0 < q)
    (hc : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) :
    (1 + H / (T + q * P)).log2 ≤ count (fun m => orCol 0 (T + m)) (q * P) H := by
  have hK : 0 < T + q * P := Nat.add_pos_right T (Nat.mul_pos hq hP)
  exact log_lower_bound_of_doubling_window (fun m => orCol 0 (T + m)) (q * P) (T + q * P) H hK
    (fun n => universal_doubling_window_defect T P q n hP hq hc)

/-- Universal all-period logarithmic defect lower bound for every initial row with a leftmost
black cell at `lo` (`row lo = true`, `∀ p < lo, row p = false`) and every column `i ≥ lo`. -/
theorem finite_left_edge_all_period_log_lower_bound
    (row : Int → Bool) (lo i : Int) (hlo : row lo = true) (hvac : ∀ p, p < lo → row p = false)
    (hli : lo ≤ i) (T P q H : Nat) (hP : 0 < P) (hq : 0 < q)
    (hc : ∀ t, T ≤ t → evol row (t + P) i = evol row t i) :
    (1 + H / (T + q * P + (i - lo).toNat)).log2 ≤
      count (fun m => Rule30FiniteMaskedJen.orCol row i (T + m)) (q * P) H := by
  have hmult : ∀ k t, T ≤ t → evol row (t + k * P) i = evol row t i := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      rw [Nat.succ_mul, ← Nat.add_assoc, hc _ (by omega), ih t ht]
  let K := T + q * P + (i - lo).toNat
  have hK : 0 < K := by dsimp [K]; have := Nat.mul_pos hq hP; omega
  refine log_lower_bound_of_doubling_window (fun m => Rule30FiniteMaskedJen.orCol row i (T + m))
    (q * P) K H hK (fun n => ?_)
  let t₁ := T + n
  let t₂ := T + n + q * P
  let m := t₂ + (i - lo).toNat
  have hlt : t₁ < t₂ := by
    have := Nat.mul_pos hq hP
    dsimp [t₁, t₂]
    omega
  have hm : i - (m : Int) = lo - (t₂ : Int) := by
    dsimp [m]
    omega
  apply Classical.byContradiction
  intro hnone
  apply Rule30FiniteMaskedJen.window_jen_col hlo hvac m hlt hm
  · intro s _
    dsimp [t₁, t₂]
    rw [show T + n + q * P + s = (T + n + s) + q * P by omega]
    exact (hmult q (T + n + s) (by omega)).symm
  · intro s hs
    apply Classical.byContradiction
    intro hne
    apply hnone
    refine ⟨n + s, by omega, ?_, ?_⟩
    · dsimp [m, t₂, K] at hs ⊢; omega
    · rw [show T + (n + s) = t₁ + s by dsimp [t₁]; omega,
          show T + (n + s + q * P) = t₂ + s by dsimp [t₂]; omega]
      exact hne

/-- Period-4 one-informative-phase mask hypothesis: from time `T`, the center column repeats `c`
modulo 4 and the OR-mask `orCol 0` agrees with `m` except at phase `r`, where it reads `u n`. -/
def AlignedMask (T r : Nat) (c m u : Nat → Bool) : Prop :=
  (∀ n i, i < 4 → cell (T + 4 * n + i) 0 = c i) ∧
  (∀ n i, i < 4 → orCol 0 (T + 4 * n + i) = (if i = r then u n else m i))

/-- Block-index doubling allowance `p + ceil(T / 4)` for period-4 aligned masks. -/
def allowance (T p : Nat) : Nat := p + (T + 3) / 4

/-- Two restarts of the single-seed orbit under `AlignedMask` supply a lag-`p` defect in
`[n, 2 * n + allowance T p)`. -/
theorem defect_window {T r : Nat} {c m u : Nat → Bool}
    (tail : AlignedMask T r c m u) (n p : Nat) (pos : 0 < p) :
    ∃ j, n ≤ j ∧ j < 2 * n + allowance T p ∧ u j ≠ u (j + p) := by
  let A := T + 4 * n
  let B := T + 4 * (n + p)
  apply Classical.byContradiction
  intro none
  have loc (k s : Nat) : T + 4 * k + s = T + 4 * (k + s / 4) + s % 4 := by omega
  have ctrl (s : Nat) : cell (A + s) 0 = cell (B + s) 0 := by
    change cell (T + 4 * n + s) 0 = cell (T + 4 * (n + p) + s) 0
    rw [loc n s, loc (n + p) s, tail.1 _ _ (by omega), tail.1 _ _ (by omega)]
  have mask (s : Nat) (hs : s < B) : orCol 0 (A + s) = orCol 0 (B + s) := by
    change orCol 0 (T + 4 * n + s) = orCol 0 (T + 4 * (n + p) + s)
    rw [loc n s, loc (n + p) s, tail.2 _ _ (by omega), tail.2 _ _ (by omega)]
    by_cases phase : s % 4 = r
    · simp only [phase, ite_true]
      rw [show n + p + s / 4 = n + s / 4 + p by omega]
      apply Classical.byContradiction
      intro defect
      have stop : n + s / 4 < 2 * n + allowance T p := by
        dsimp [B] at hs
        unfold allowance
        omega
      exact none ⟨n + s / 4, by omega, stop, defect⟩
    · simp [phase]
  exact window_jen_col (t₁ := A) (t₂ := B) (i := 0) B (by dsimp [A, B]; omega)
    (by omega) (fun s _ => ctrl s) mask

/-- Every positive lag `p` obeys the logarithmic count lower bound
`Nat.log2 (1 + H / allowance T p) ≤ count u p H` under `AlignedMask`. -/
theorem logarithmic {T r : Nat} {c m u : Nat → Bool}
    (tail : AlignedMask T r c m u) (p H : Nat) (pos : 0 < p) :
    (1 + H / allowance T p).log2 ≤ count u p H := by
  have hK : 0 < allowance T p := by unfold allowance; omega
  exact log_lower_bound_of_doubling_window u p (allowance T p) H hK
    (fun n => defect_window tail n p pos)

/-- Specialization to white-aligned `0111` single-seed center tails: the column-`1` stream at the
white phase satisfies the all-lag logarithmic defect lower bound. -/
theorem singleton_0111 (T : Nat)
    (tail : ∀ s, cell (T + s) 0 = decide (s % 4 ≠ 0)) (p H : Nat) (pos : 0 < p) :
    (1 + H / allowance T p).log2 ≤ count (fun n => cell (T + 4 * n) 1) p H := by
  have center (n i : Nat) (fit : i < 4) :
      cell (T + 4 * n + i) 0 = decide (i ≠ 0) := by
    rw [Nat.add_assoc, tail, show (4 * n + i) % 4 = i by omega]
  apply logarithmic (c := fun i => decide (i ≠ 0)) (m := fun _ => true) (r := 0)
    ⟨center, ?_⟩ p H pos
  intro n i fit
  rw [orCol, center n i fit]
  by_cases zero : i = 0
  · subst i
    simp
  · simp [zero]

end Ruliology.CellularAutomata.Rule30QuantitativeMaskedJen
