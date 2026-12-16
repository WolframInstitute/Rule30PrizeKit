module

public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# Pair-window collisions deep inside the Rule 30 cone

`pair t x` marks two adjacent black cells `x`, `x + 1` on row `t` of the singleton orbit. For every
radius `r`, onset `T` and margin `D` there is a row `t ≥ T` with two positions `a` and `b = a - 8`
whose radius-`r` windows of `pair` agree although the next pair bits differ
(`deep_pair_collision`). Every cell the two windows read lies inside the light cone, more than `D`
sites from both edges and from the white gap before the right edge. The pair field is not white
there: it is black at `a + 1` and at `b + 1`, which lie in the windows as soon as `r ≥ 1`.

So the collision is not an effect of the right edge. It comes from the rows just before a multiple
`N` of a large power of two. On row `N` the diagonals `R 1, …, R m` are white. Running the diagonal
recurrence backwards in time, the values of diagonal `k + 2` at times `N - 1, …, N - 21` are a fixed
function of those of diagonals `k` and `k + 1` (`scan_back`). Going west, the rows before `N` are
therefore the run of one finite automaton `st`, and this run has period `24` (`st_period`). Row
`N - 21` has cells of period `24` but pairs of period `8` (`pbit_period`), while the pairs of the
next row do not have period `8`. Two positions `8` apart then see the same pairs and have different
successors.

`no_tail_uniform_pair_update_deep` draws the consequence: no update of any fixed radius, even one
that depends on the age, predicts `pair` on a tail, even if it only has to be right at positions
whose windows keep the distance `D` from both edges and from the white gap.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DeepPairProjection

open Rule30Jen Rule30Diagonals Rule30RightPeriods

/-- Cells `x` and `x + 1` are both black on row `t`. -/
def pair (t : Nat) (x : Int) : Bool := cell t x && cell t (x + 1)

/-- The white gap before the right edge of row `t` has length `g`: the cells `t - 1, …, t - g` are
white and the cell `t - g - 1` is black. -/
def WhiteGap (t g : Nat) : Prop :=
  (∀ k : Nat, 1 ≤ k → k ≤ g → cell t ((t : Int) - k) = false) ∧
    cell t ((t : Int) - (g + 1 : Nat)) = true

/-! ### The diagonals before a multiple of a power of two -/

/-- Diagonal `k` at the times `s - 1, s - 2, …, s - L`. -/
def back (k : Nat) : Nat → Nat → List Bool
  | _, 0 => []
  | s, L + 1 => R k (s - 1) :: back k (s - 1) L

/-- The diagonal recurrence run backwards in time from the value `v`. -/
def scan : Bool → List Bool → List Bool → List Bool
  | v, a :: as, b :: bs => xor v (b || a) :: scan (xor v (b || a)) as bs
  | _, _, _ => []

theorem scan_back (k : Nat) : ∀ L s, L ≤ s →
    scan (R (k + 2) s) (back k s L) (back (k + 1) s L) = back (k + 2) s L
  | 0, _, _ => rfl
  | L + 1, 0, h => absurd h (by omega)
  | L + 1, s + 1, h => by
    have e : xor (R (k + 2) (s + 1)) (R (k + 1) s || R k s) = R (k + 2) s := by
      rw [R_step k s]
      cases R (k + 2) s <;> cases R (k + 1) s <;> cases R k s <;> rfl
    simp only [back, scan, Nat.add_sub_cancel, e]
    rw [scan_back k L s (by omega)]

theorem back_getD (k : Nat) : ∀ L s i, i < L → (back k s L).getD i false = R k (s - (i + 1))
  | 0, _, _, h => absurd h (by omega)
  | _ + 1, _, 0, _ => rfl
  | L + 1, s, i + 1, h => by
    rw [back, List.getD_cons_succ, back_getD k L (s - 1) i (by omega)]
    exact R_congr rfl (by omega)

/-- Two adjacent diagonals over the `21` rows before row `N`, as a function of the depth alone. -/
def st : Nat → List Bool × List Bool
  | 0 => (List.replicate 21 true,
      [true, false, true, false, true, false, true, false, true, false, true, false, true, false,
        true, false, true, false, true, false, true])
  | k + 1 => ((st k).2, scan false (st k).1 (st k).2)

theorem st_eq {m u : Nat} (hN : 21 ≤ 2 ^ m * u) : ∀ k, k + 1 ≤ m →
    st k = (back k (2 ^ m * u) 21, back (k + 1) (2 ^ m * u) 21)
  | 0, hm => by
    obtain ⟨w, hw⟩ : ∃ w, 2 ^ m * u = 2 * w + 22 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m') 2, Nat.mul_assoc] at hN ⊢
      exact ⟨2 ^ m' * u - 11, by omega⟩
    have odd (i : Nat) (h : i % 2 = 1) : R 1 (2 * w + i) = true := by
      rw [R_one_eq, show (2 * w + i) % 2 = 1 by omega]; rfl
    have even (i : Nat) (h : i % 2 = 0) : R 1 (2 * w + i) = false := by
      rw [R_one_eq, show (2 * w + i) % 2 = 0 by omega]; rfl
    have even0 : R 1 (2 * w) = false := even 0 rfl
    rw [hw]
    simp [st, back, R_zero, odd, even, List.replicate]
  | k + 1, hm => by
    have white : R (k + 2) (2 ^ m * u) = false := by
      rw [((per_R_periodic (k + 2)).pow_mono hm).at_mul, R_init (by omega)]
    rw [st, st_eq hN k (by omega), ← scan_back k 21 _ hN, white]

/-- The automaton has period `24` in the depth. -/
theorem st_period : ∀ k, st (k + 1 + 24) = st (k + 1)
  | 0 => by decide +kernel
  | k + 1 => by
    rw [show k + 1 + 1 + 24 = (k + 1 + 24) + 1 by omega, st, st_period k]
    rfl

theorem st_mod (i : Nat) : ∀ q, st (24 * q + (i + 1)) = st (i + 1)
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]
  | q + 1 => by
    rw [show 24 * (q + 1) + (i + 1) = (24 * q + i) + 1 + 24 by omega, st_period,
      show 24 * q + i + 1 = 24 * q + (i + 1) by omega, st_mod i q]

/-! ### Pairs on row `N - 21` and on the row after it -/

/-- The pair bit at depths `k + 1`, `k` on row `N - (i + 1)`. -/
def bit (i k : Nat) : Bool := (st k).2.getD i false && (st k).1.getD i false

theorem pair_eq_bit {m u : Nat} (hN : 21 ≤ 2 ^ m * u) {i k : Nat} (hi : i < 21) (hk : k + 1 ≤ m)
    {t : Nat} (ht : t + (i + 1) = 2 ^ m * u) {x : Int} (hx : x = (t : Int) - (k + 1 : Nat)) :
    pair t x = bit i k := by
  have e : 2 ^ m * u - (i + 1) = t := by omega
  rw [bit, st_eq hN k hk, back_getD _ _ _ _ hi, back_getD _ _ _ _ hi, e, hx]
  unfold pair R
  rw [cell_congr (show (t : Int) - (k + 1 : Nat) + 1 = (t : Int) - (k : Nat) by omega)]

/-- On row `N - 21` the pairs have period `8` in the depth. -/
theorem pbit_period (k : Nat) (hk : 1 ≤ k) : bit 20 (k + 8) = bit 20 k := by
  have base : ∀ i : Fin 24, bit 20 (i.val + 1 + 8) = bit 20 (i.val + 1) := by decide +kernel
  obtain ⟨q, i, hi, rfl⟩ : ∃ q i, i < 24 ∧ k = 24 * q + (i + 1) :=
    ⟨(k - 1) / 24, (k - 1) % 24, by omega, by omega⟩
  have h := base ⟨i, hi⟩
  unfold bit at h ⊢
  rw [show 24 * q + (i + 1) + 8 = 24 * q + (i + 8 + 1) by omega, st_mod, st_mod]
  simpa only [show i + 1 + 8 = i + 8 + 1 by omega] using h

/-! ### The collision -/

/-- **Deep collision.** For every radius `r`, onset `T` and margin `D` there are a row `t ≥ T` and
two positions `a` and `b = a - 8` with equal radius-`r` windows of `pair` and different next pair
bits. All cells read by the windows, from `b - r` to `a + r + 1`, are more than `D` sites inside the
left edge `-t` and more than `D` sites west of the white gap (of length `g`) before the right edge
`t`. The pair field is black at `a + 1` and `b + 1`, so for `r ≥ 1` the windows are not white. The
rows used have `g = 0`: the cell `t - 1` is black. -/
theorem deep_pair_collision (r T D : Nat) :
    ∃ (t g : Nat) (a b : Int), T ≤ t ∧ WhiteGap t g ∧
      -(t : Int) + D < b - r ∧ b + 8 = a ∧ a + r + 1 + D < (t : Int) - g ∧
      (∀ j : Int, -(r : Int) ≤ j → j ≤ r → pair t (a + j) = pair t (b + j)) ∧
      pair t (a + 1) = true ∧ pair t (b + 1) = true ∧
      pair (t + 1) a = true ∧ pair (t + 1) b = false := by
  obtain ⟨q, hq⟩ : ∃ q, q = r + D + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 24 * q + r + 60 := ⟨_, rfl⟩
  have hpow : m < 2 ^ m := Nat.lt_two_pow_self
  have hmul : 2 ^ m * (T + 1) = 2 ^ m * T + 2 ^ m := Nat.mul_succ _ _
  have hT : T ≤ 2 ^ m * T := Nat.le_mul_of_pos_left T (by omega)
  have hN : 21 ≤ 2 ^ m * (T + 1) := by omega
  obtain ⟨t, ht⟩ : ∃ t, t + 21 = 2 ^ m * (T + 1) := ⟨2 ^ m * (T + 1) - 21, by omega⟩
  -- the pairs of rows `t` and `t + 1`, read off the automaton
  have now (k : Nat) (hk : k + 1 ≤ m) (x : Int) (hx : x = (t : Int) - (k + 1 : Nat)) :
      pair t x = bit 20 k := pair_eq_bit hN (by omega) hk ht hx
  have next (k : Nat) (hk : k + 1 ≤ m) (x : Int) (hx : x = ((t + 1 : Nat) : Int) - (k + 1 : Nat)) :
      pair (t + 1) x = bit 19 k := pair_eq_bit hN (by omega) hk (by omega) hx
  have red (i j : Nat) : bit i (24 * q + (j + 1)) = bit i (j + 1) := by
    unfold bit; rw [st_mod]
  -- row `t` is odd, so the cell before its right edge is black
  have edge : cell t ((t : Int) - (0 + 1 : Nat)) = true := by
    have hodd : t % 2 = 1 := by
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by
        rw [← Nat.pow_succ', show (m - 1).succ = m by omega]
      rw [this, Nat.mul_assoc] at ht
      omega
    show R 1 t = true
    rw [R_one_eq, hodd]; rfl
  refine ⟨t, 0, (t : Int) - (24 * q + 36 : Nat), (t : Int) - (24 * q + 44 : Nat), by omega,
    ⟨fun k h1 h2 => absurd h1 (by omega), edge⟩, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro j low high
    obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = (24 * q + 35 : Nat) - j :=
      ⟨((24 * q + 35 : Nat) - j : Int).toNat, by omega⟩
    rw [now k (by omega) _ (by omega), now (k + 8) (by omega) _ (by omega),
      pbit_period k (by omega)]
  · rw [now (24 * q + (33 + 1)) (by omega) _ (by omega), red]; decide +kernel
  · rw [now (24 * q + (41 + 1)) (by omega) _ (by omega), red]; decide +kernel
  · rw [next (24 * q + (35 + 1)) (by omega) _ (by omega), red]; decide +kernel
  · rw [next (24 * q + (43 + 1)) (by omega) _ (by omega), red]; decide +kernel

/-- **No local update of the pairs, even deep inside the cone.** Let `update` be any rule of radius
`r`, which may depend on the age. On no tail `t ≥ T` does it give the next pair bit at all positions
`x` whose window lies more than `D` sites inside the left edge and more than `D` sites west of the
white gap before the right edge. -/
theorem no_tail_uniform_pair_update_deep (r T D : Nat)
    (update : Nat → (Int → Bool) → Bool) (respects :
      ∀ t (u v : Int → Bool), (∀ j : Int, -(r : Int) ≤ j → j ≤ r → u j = v j) →
        update t u = update t v) :
    ¬ ∀ t g, T ≤ t → WhiteGap t g → ∀ x : Int,
      -(t : Int) + D < x - r → x + r + 1 + D < (t : Int) - g →
        pair (t + 1) x = update t (fun j => pair t (x + j)) := by
  intro works
  obtain ⟨t, g, a, b, ht, hg, hb, hab, ha, same, -, -, nexta, nextb⟩ := deep_pair_collision r T D
  have h := respects t _ _ same
  rw [← works t g ht hg a (by omega) ha, ← works t g ht hg b hb (by omega), nexta, nextb] at h
  exact Bool.noConfusion h

end Ruliology.CellularAutomata.Rule30DeepPairProjection
