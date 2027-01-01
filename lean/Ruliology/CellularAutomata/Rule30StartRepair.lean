module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-!
# Rule 30: a few more cells give almost every start a center that never repeats

Take all `2 ^ m` rows on `m` given cells, white elsewhere, and any cell `c` as the center. For all but
at most a share `1 / (n + 1)` of them, writing suitable colors on at most `n` cells next to one end of
the `m` cells gives a row whose center column is not eventually periodic. The number `n` does not
depend on the length `m`, nor on `c`.

* `repair_share`: call a row stuck (`Stuck`) if its center is eventually periodic however the next
  `k ≤ n` cells at the right end, or the next `k ≤ n` cells at the left end, are written. A list of
  different stuck rows on `m` cells has at most `2 ^ m / (n + 1)` members.
* `repair`: a row that is not stuck has such a repair.
* `not_stuck_of_le`: no row on `m ≥ 1` cells is stuck if `n ≥ m`, so every row on `m` cells is repaired by
  at most `m` cells.

**Method.** At most one column of a nonzero finite row is eventually periodic (Jen's theorem,
`Rule30FiniteConfigs.periodic_column_unique`). A row on `m + n` cells contains `n + 1` windows of `m`
cells. If two of them, `d ≤ n` cells apart, hold stuck words, cut the row down to these two windows: it
is an extension of the first word by `d` cells on the right and of the second one by `d` cells on the
left, so it has two eventually periodic columns, `d` cells apart (`no_overlap`). So each of the
`2 ^ (m + n)` rows has at most one stuck window. Each stuck word is the window at each of the `n + 1`
places in `2 ^ n` rows.

**What this does not show.** It gives no single row with a center that never repeats, and nothing about
the single black cell. It uses only that at most one column repeats, so the same proof works for
Rules 90 and 150, where the center of the single cell does repeat. Whether one `n` repairs every row, for
all `m` at once, is not decided here.

**Related work.** That at most one column of a finite row is eventually periodic is due to E. Jen, for
Rules 30, 86, 90, 150, 154 and 210: *Aperiodicity in one-dimensional cellular automata*, Los Alamos
report LA-UR-90-761 (1990), Proposition 3, which refers to J. Stat. Phys. 43 (1986), 219-242. That
report does not count starts or extend them; the counting is the step added here.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30StartRepair
open Rule30Jen Rule30Realization Rule30FiniteConfigs

/-- The row with the binary digits of `z` on the cells `0, 1, 2, ...`, white elsewhere. -/
def row (z : Nat) : Int → Bool := fun p => decide (0 ≤ p) && z.testBit p.toNat

/-- Column `c` of the row `z` is eventually periodic. -/
def Repeats (z : Nat) (c : Int) : Prop := EventuallyPeriodic fun t => evol (row z) t c

theorem row_neg (z : Nat) {p : Int} (h : p < 0) : row z p = false := by
  simp [row]; omega

theorem row_nat (z n : Nat) : row z (n : Int) = z.testBit n := by simp [row]

/-- At most one column repeats. -/
theorem one_column {z : Nat} (hz : z ≠ 0) {c d : Int} (h : Repeats z c) (h' : Repeats z d) : c = d := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hz
  have fin : Rule30PeriodTwoSideways.FinConfig (row z) := by
    refine ⟨z, fun p hp => ?_⟩
    rcases Int.lt_or_le p 0 with h | h
    · exact row_neg z h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [row_nat]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by simpa using hp) (Nat.le_of_lt Nat.lt_two_pow_self))
  obtain ⟨lo, h1, h2⟩ := exists_leftmost fin ⟨(i : Int), by rw [row_nat]; exact hi⟩
  exact periodic_column_unique h1 h2 c d h h'

theorem row_shift (u k : Nat) : row (2 ^ k * u) = shiftConfig (row u) (-k) := by
  funext p
  show row _ p = row u (p + -k)
  rcases Int.lt_or_le p k with h | h
  · rw [row_neg u (by omega)]
    rcases Int.lt_or_le p 0 with g | g
    · exact row_neg _ g
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le g
      rw [row_nat, Nat.testBit_two_pow_mul]; simp; omega
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p + -k by omega)
    rw [hn, show p = ((k + n : Nat) : Int) by omega, row_nat, row_nat, Nat.testBit_two_pow_mul]
    simp

theorem repeats_shift {u k : Nat} {c : Int} : Repeats (2 ^ k * u) (c + k) ↔ Repeats u c := by
  unfold Repeats
  simp only [row_shift, evol_shiftConfig, show c + (k : Int) + -k = c by omega]

/-- The row `w` on the cells `0, ..., m - 1`, with center `c`, is stuck: however the next `k ≤ n` cells
at one end are written, the center repeats. With digits `a` on `k` new cells at the left end the row,
moved right by `k` cells, is `a + 2 ^ k * w`. -/
def Stuck (n m : Nat) (c : Int) (w : Nat) : Prop :=
  ∀ k, k ≤ n → ∀ a, a < 2 ^ k → Repeats (w + 2 ^ m * a) c ∧ Repeats (a + 2 ^ k * w) (c + k)

/-- A row that is not stuck is repaired by at most `n` cells at one end. -/
theorem repair {n m w : Nat} {c : Int} (h : ¬ Stuck n m c w) :
    ∃ k, k ≤ n ∧ ∃ a, a < 2 ^ k ∧ (¬ Repeats (w + 2 ^ m * a) c ∨ ¬ Repeats (a + 2 ^ k * w) (c + k)) := by
  apply Classical.byContradiction
  intro no
  exact h fun k hk a ha =>
    ⟨Classical.byContradiction fun e => no ⟨k, hk, a, ha, Or.inl e⟩,
      Classical.byContradiction fun e => no ⟨k, hk, a, ha, Or.inr e⟩⟩

theorem not_stuck_zero {n m : Nat} (hn : 1 ≤ n) (c : Int) : ¬ Stuck n m c 0 := by
  intro h
  obtain ⟨a, b⟩ := h 1 hn 1 (by decide)
  rw [Nat.zero_add, show c = (c - m) + m by omega, repeats_shift] at a
  have := one_column (z := 1) (by decide) a (by simpa using b)
  omega

/-- Two stuck windows of one row are not `d ≤ n` cells apart. -/
theorem no_overlap {n m d u : Nat} {c : Int} (hd : 0 < d) (hdn : d ≤ n) (hu : u < 2 ^ (m + d))
    (h0 : Stuck n m c (u % 2 ^ m)) (h1 : Stuck n m c (u / 2 ^ d)) : False := by
  have a := (h0 d hdn (u / 2 ^ m) (Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add]))).1
  have b := (h1 d hdn (u % 2 ^ d) (Nat.mod_lt _ (Nat.two_pow_pos d))).2
  rw [Nat.mod_add_div] at a b
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · rw [Nat.zero_mod] at h0
    exact not_stuck_zero (by omega) c h0
  · have := one_column (by omega) a b
    omega

/-- **As many cells as the row has repair every row.** Two copies of a nonzero row side by side
have two centers, `m` cells apart, and at most one of the two columns repeats. -/
theorem not_stuck_of_le {n m w : Nat} (hm : 0 < m) (h : m ≤ n) (hw : w < 2 ^ m) (c : Int) :
    ¬ Stuck n m c w := by
  intro s
  refine no_overlap (n := n) (m := m) (d := m) (u := w + 2 ^ m * w) (c := c) hm h ?_ ?_ ?_
  · have := Nat.mul_le_mul_left (2 ^ m) (Nat.succ_le_of_lt hw)
    rw [Nat.mul_succ, ← Nat.pow_add] at this
    omega
  · rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
  · rwa [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hw, Nat.zero_add]

/-- The row on `m + n` cells with `w` in the window at place `k` and the digits of `j` around it. -/
def place (m k j w : Nat) : Nat := j % 2 ^ k + 2 ^ k * (w + 2 ^ m * (j / 2 ^ k))

theorem place_low (m k j w : Nat) : place m k j w % 2 ^ k = j % 2 ^ k := by
  unfold place
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem place_div (m k j w : Nat) : place m k j w / 2 ^ k = w + 2 ^ m * (j / 2 ^ k) := by
  unfold place
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k)), Nat.zero_add]

theorem place_window {m w : Nat} (hw : w < 2 ^ m) (k j : Nat) : place m k j w / 2 ^ k % 2 ^ m = w := by
  rw [place_div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]

theorem place_high {m w : Nat} (hw : w < 2 ^ m) (k j : Nat) :
    place m k j w / 2 ^ k / 2 ^ m = j / 2 ^ k := by
  rw [place_div, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hw, Nat.zero_add]

theorem place_lt {m n k j w : Nat} (hw : w < 2 ^ m) (hk : k ≤ n) (hj : j < 2 ^ n) :
    place m k j w < 2 ^ (m + n) := by
  have h : place m k j w / 2 ^ k / 2 ^ m < 2 ^ (n - k) := by
    rw [place_high hw]
    exact Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, show k + (n - k) = n by omega])
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add] at h
  have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (k + m))).1 h
  rwa [← Nat.pow_add, show n - k + (k + m) = m + n by omega] at this

/-- One row has stuck windows at one place only. -/
theorem one_window {n m k l z : Nat} {c : Int} (hkl : k < l) (hl : l ≤ n)
    (h0 : Stuck n m c (z / 2 ^ k % 2 ^ m)) (h1 : Stuck n m c (z / 2 ^ l % 2 ^ m)) : False := by
  refine no_overlap (n := n) (m := m) (d := l - k) (u := z / 2 ^ k % 2 ^ (m + (l - k))) (c := c)
    (by omega) (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _)) ?_ ?_
  · rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  · rw [Nat.add_comm m, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show k + (l - k) = l by omega]
    exact h1

theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β} (hl : l.Nodup)
    (h : ∀ a, a ∈ l → (f a).Nodup)
    (d : ∀ a, a ∈ l → ∀ b, b ∈ l → ∀ x, x ∈ f a → x ∈ f b → a = b) : (l.flatMap f).Nodup :=
  List.pairwise_flatMap.2 ⟨h, List.Pairwise.imp_of_mem
    (fun ha hb ne x hx _ hy e => ne (d _ ha _ hb x hx (e ▸ hy))) hl⟩

/-- **All but a share `1 / (n + 1)` of the rows can be repaired with `n` cells.** For all `m`, `n` and
`c`: if `L` lists different rows on `m` cells that are stuck, then `(n + 1) * L.length ≤ 2 ^ m`. -/
theorem repair_share (n m : Nat) (c : Int) {L : List Nat} (hL : L.Nodup)
    (h : ∀ w, w ∈ L → w < 2 ^ m ∧ Stuck n m c w) : (n + 1) * L.length ≤ 2 ^ m := by
  let R := (List.range (n + 1)).flatMap fun k => (List.range (2 ^ n)).flatMap fun j =>
    L.map (place m k j)
  have len : R.length = (n + 1) * (2 ^ n * L.length) := by
    simp [R, List.length_flatMap, List.map_const', List.sum_replicate_nat]
  have nodup : R.Nodup := by
    refine nodup_flatMap List.nodup_range (fun k _ => nodup_flatMap List.nodup_range (fun j _ => ?_) ?_) ?_
    · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun ha hb ne e => ne ?_) hL)
      rw [← place_window (h _ ha).1 k j, e, place_window (h _ hb).1]
    · intro i _ j _ z hi hj
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hi
      obtain ⟨w, hw, e⟩ := List.mem_map.1 hj
      rw [← Nat.mod_add_div i (2 ^ k), ← Nat.mod_add_div j (2 ^ k), ← place_low m k i v,
        ← place_high (h v hv).1 k i, ← e, place_low, place_high (h w hw).1]
    · intro k hk l hl z hz hz'
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hz
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hz'
      obtain ⟨v, hv, ev⟩ := List.mem_map.1 hi
      obtain ⟨w, hw, ew⟩ := List.mem_map.1 hj
      have sk : Stuck n m c (z / 2 ^ k % 2 ^ m) := by
        rw [← ev, place_window (h v hv).1]; exact (h v hv).2
      have sl : Stuck n m c (z / 2 ^ l % 2 ^ m) := by
        rw [← ew, place_window (h w hw).1]; exact (h w hw).2
      have := List.mem_range.1 hk
      have := List.mem_range.1 hl
      rcases Nat.lt_trichotomy k l with g | g | g
      · exact (one_window g (by omega) sk sl).elim
      · exact g
      · exact (one_window g (by omega) sl sk).elim
  have small := nodup.length_le_of_subset (l₂ := List.range (2 ^ (m + n))) (fun z hz => by
    obtain ⟨k, hk, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨j, hj, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    have := List.mem_range.1 hk
    exact List.mem_range.2 (place_lt (h w hw).1 (by omega) (List.mem_range.1 hj)))
  rw [len, List.length_range, Nat.mul_left_comm, Nat.pow_add, Nat.mul_comm (2 ^ m)] at small
  exact Nat.le_of_mul_le_mul_left small (Nat.two_pow_pos n)

end Rule30StartRepair
end Ruliology.CellularAutomata
