module

public import Ruliology.CellularAutomata.Rule30StartRepair
public import Ruliology.CellularAutomata.Rule30Popcount
public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30FirstWitnessDelay

/-!
# Rule 30: at most half of all finite starts repeat in a given column

A start is a row on `m` cells, white elsewhere, written as a number `z < 2 ^ m` (`Rule30StartRepair.row`: digit `i`
is the cell `i`). Fix any column `c`, for example the middle one (`m = 2 * n + 1`, `c = n`). "Repeats" means: is
eventually periodic, with any period and any starting time.

* `half`: of the `2 ^ m - 1` starts that are not white, at most `2 ^ (m - 1)` repeat in column `c`. So at least
  `2 ^ (m - 1) - 1` starts, half of all but one, never repeat there. The theorem is stated for the numbers
  below any `B`.
* `sparse`, `almost_all`: of the starts with exactly `k ≥ 1` black cells on `m` cells at most the share `k / m`
  repeats in column `c`. So almost all starts with few black cells (`k / m` small) never repeat in the middle.
* `cells`: for every `e ≥ 1` there are fewer than `e` columns in which at least the share `1 / e` of the starts
  on `m` cells repeats.
* `share`: the general form. In every class of rows that does not change under translation, the repeating
  rows are at most as many as the rows of the class whose first cell is black.

**Method.** A start that is not white is a shape (a row with a black first cell, an odd number) and a place. If one
shape repeated in column `c` at two places, it would have two repeating columns, against Jen's theorem
(`Rule30StartRepair.one_column`). So repeating starts have different shapes (`one_place`).

**Why this stops at one half** (`mid_half`). Call the cell in the middle of the support of a row, rounded down, its
midpoint (`Mid`). The midpoint behaves as the repeating column must: a row has at most one (`mid_unique`), it moves
with the row (`mid_translate`), and it is kept by every tick of Rule 30 (`mid_evol`), because both ends of the support
move out by one cell per tick. But for every `n` half of all rows on `[-n, n]` have their midpoint at the cell `0`. So
an argument that uses only these three properties cannot show that the share tends to `0`. With one more fact about
Rule 30, `Rule30StartsThreeSevenths` lowers the bound to three sevenths.

**What this does not show.** It gives no single start with a center that never repeats, and nothing about the single
black cell. It says nothing about the starts whose two end cells are both black, since each of these has only one
place. Whether the share of the starts on `[-n, n]` that repeat in the middle tends to `0` is open here. Apart from
`mid_evol`, only Jen's theorem is used, so the bounds hold for Rules 90 and 150 too.

**Related work.** That at most one column of a finite row is eventually periodic is due to E. Jen, for Rules 30, 86, 90,
150, 154 and 210: *Aperiodicity in one-dimensional cellular automata*, Los Alamos report LA-UR-90-761 (1990),
Proposition 3, which refers to J. Stat. Phys. 43 (1986), 219-242. `Rule30StartRepair` counts starts that cannot be
repaired by a few more cells. `Rule30AlternatingStarts` is about the starts `1`, `101`, `10101`, ….
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30HalfOfStarts
open Rule30StartRepair Rule30Popcount Rule30FiniteRoots Rule30Realization

/-- Every nonzero row is a shape, that is a row with a black first cell (an odd number), moved to the right. -/
theorem exists_shape (z : Nat) (h : z ≠ 0) : ∃ u, u % 2 = 1 ∧ ∃ v, z = 2 ^ v * u := by
  obtain ⟨j, v, e⟩ := Rule30FirstWitnessDelay.odd_part z (Nat.pos_of_ne_zero h)
  exact ⟨2 * j + 1, by omega, v, by rw [Nat.mul_comm]; exact e⟩

/-- A given column `c` repeats for at most one place of a shape. -/
theorem one_place {u v w : Nat} {c : Int} (hu : u ≠ 0) (h : Repeats (2 ^ v * u) c)
    (h' : Repeats (2 ^ w * u) c) : v = w := by
  have a : Repeats u (c - v) := repeats_shift.1 (by rwa [show c - (v : Int) + v = c by omega])
  have b : Repeats u (c - w) := repeats_shift.1 (by rwa [show c - (w : Int) + w = c by omega])
  have := one_column hu a b
  omega

/-- **The count.** Let `G` be a class of rows that does not change when a row is moved by one cell. A list of
different nonzero rows below `B` in `G` whose column `c` repeats is at most as long as the list of the rows
below `B` in `G` with a black first cell. -/
theorem share (c : Int) (B : Nat) (G : Nat → Bool) (hG : ∀ z, G (2 * z) = G z) {L : List Nat}
    (hL : L.Nodup) (h : ∀ z, z ∈ L → z ≠ 0 ∧ z < B ∧ G z = true ∧ Repeats z c) :
    L.length ≤ ((List.range B).filter fun z => z % 2 == 1 && G z).length := by
  have hG' : ∀ v u, G (2 ^ v * u) = G u := by
    intro v u
    induction v with
    | zero => simp
    | succ v ih => rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc, hG, ih]
  let f : Nat → Nat := fun z => if h : z ≠ 0 then Classical.choose (exists_shape z h) else 0
  have hf : ∀ z, z ≠ 0 → f z % 2 = 1 ∧ ∃ v, z = 2 ^ v * f z := by
    intro z hz
    have := Classical.choose_spec (exists_shape z hz)
    simpa only [f, dite_eq_left hz] using this
  have nd : (L.map f).Nodup := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {a b} ha hb ne e => ne ?_) hL)
    obtain ⟨odd, v, hv⟩ := hf a (h a ha).1
    obtain ⟨_, w, hw⟩ := hf b (h b hb).1
    have ra := (h a ha).2.2.2
    have rb := (h b hb).2.2.2
    rw [hv] at ra
    rw [hw, ← e] at rb
    have := one_place (by omega) ra rb
    rw [hv, hw, ← e, this]
  have sub : L.map f ⊆ (List.range B).filter fun z => z % 2 == 1 && G z := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨odd, v, hv⟩ := hf z (h z hz).1
    have small : f z ≤ z := by
      have := Nat.mul_le_mul_right (f z) (Nat.two_pow_pos v)
      omega
    have g : G (f z) = true := by rw [← hG' v, ← hv]; exact (h z hz).2.2.1
    have := (h z hz).2.1
    exact List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simp [odd, g]⟩
  simpa using nd.length_le_of_subset sub

/-- There are `B / 2` odd numbers below `B`. -/
theorem odd_count (B : Nat) : ((List.range B).filter fun z => z % 2 == 1 && true).length = B / 2 := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    rcases Nat.mod_two_eq_zero_or_one B with e | e <;> simp [List.filter, e] <;> omega

/-- **At most half.** Of the numbers `1, …, B - 1`, read as starts, at most `B / 2` have a repeating column `c`. -/
theorem half (c : Int) (B : Nat) {L : List Nat} (hL : L.Nodup)
    (h : ∀ z, z ∈ L → z ≠ 0 ∧ z < B ∧ Repeats z c) : 2 * L.length ≤ B := by
  have := share c B (fun _ => true) (fun _ => rfl) hL fun z hz => ⟨(h z hz).1, (h z hz).2.1, rfl, (h z hz).2.2⟩
  rw [odd_count] at this
  omega

/-- The number of rows on `m` cells with exactly `k` black cells. -/
def rows (m k : Nat) : Nat := ((List.range (2 ^ m)).filter fun z => popcount z == k).length

theorem popcount_double (z : Nat) : popcount (2 * z) = popcount z := by
  rcases Nat.eq_zero_or_pos z with rfl | h
  · rfl
  · rw [popcount_step (by omega), show 2 * z % 2 = 0 by omega, show 2 * z / 2 = z by omega, Nat.zero_add]

theorem popcount_double_add_one (z : Nat) : popcount (2 * z + 1) = popcount z + 1 := by
  rw [popcount_step (by omega), show (2 * z + 1) % 2 = 1 by omega, show (2 * z + 1) / 2 = z by omega,
    Nat.add_comm]

/-- Split by the colour of the first cell. -/
theorem filter_double (p : Nat → Bool) (n : Nat) : ((List.range (2 * n)).filter p).length =
    ((List.range n).filter fun z => p (2 * z)).length +
      ((List.range n).filter fun z => p (2 * z + 1)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ, List.range_succ]
    simp only [List.filter_append, List.length_append, ih]
    have e (q : Nat → Bool) (a b : Nat) (h : q a = p b) :
        ([a].filter q).length = ([b].filter p).length := by
      simp only [List.filter, h]; cases p b <;> rfl
    rw [e (fun z => p (2 * z)) n (2 * n) rfl, e (fun z => p (2 * z + 1)) n (2 * n + 1) rfl]
    omega

theorem rows_succ (m k : Nat) : rows (m + 1) (k + 1) = rows m (k + 1) + rows m k := by
  unfold rows
  rw [Nat.pow_succ, Nat.mul_comm, filter_double]
  simp [popcount_double, popcount_double_add_one]

theorem rows_zero (m : Nat) : rows (m + 1) 0 = rows m 0 := by
  unfold rows
  rw [Nat.pow_succ, Nat.mul_comm, filter_double]
  simp [popcount_double, popcount_double_add_one]

/-- Double count of the black cells. -/
theorem absorb (m k : Nat) : (k + 1) * rows (m + 1) (k + 1) = (m + 1) * rows m k := by
  induction m generalizing k with
  | zero => rw [rows_succ]; cases k <;> simp [rows, popcount_zero, List.range_succ]
  | succ m ih =>
    rw [rows_succ, Nat.mul_add, ih]
    cases k with
    | zero => rw [rows_zero m, Nat.zero_add, Nat.one_mul, Nat.succ_mul (m + 1)]
    | succ k =>
      have := ih k
      rw [Nat.succ_mul (k + 1), this, ← Nat.add_assoc, ← Nat.mul_add, ← rows_succ, ← Nat.succ_mul]

/-- The rows with a black first cell and `k` more black cells. -/
theorem odd_rows (m k : Nat) : ((List.range (2 ^ (m + 1))).filter fun z =>
    z % 2 == 1 && popcount z == k + 1).length = rows m k := by
  rw [Nat.pow_succ, Nat.mul_comm, filter_double]
  simp [popcount_double_add_one, rows]

/-- **Starts with `k` black cells.** Of the rows on `m` cells with exactly `k ≥ 1` black cells at most the share
`k / m` repeats in column `c`. -/
theorem sparse (c : Int) (m k : Nat) {L : List Nat} (hL : L.Nodup)
    (h : ∀ z, z ∈ L → z < 2 ^ m ∧ popcount z = k ∧ Repeats z c) (hk : 0 < k) :
    m * L.length ≤ k * rows m k := by
  cases m with
  | zero => simp
  | succ m =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := share c (2 ^ (m + 1)) (fun z => popcount z == k + 1) (fun z => by rw [popcount_double]) hL
      fun z hz => ⟨fun e => by have := (h z hz).2.1; rw [e, popcount_zero] at this; omega,
        (h z hz).1, by simp [(h z hz).2.1], (h z hz).2.2⟩
    rw [odd_rows] at this
    rw [absorb]
    exact Nat.mul_le_mul_left _ this

/-- If `e * k ≤ m`, at most one in `e` of the rows on `m` cells with `k` black cells repeats in column `c`. -/
theorem almost_all (c : Int) (m k e : Nat) {L : List Nat} (hL : L.Nodup)
    (h : ∀ z, z ∈ L → z < 2 ^ m ∧ popcount z = k ∧ Repeats z c) (hk : 0 < k) (he : e * k ≤ m) :
    e * L.length ≤ rows m k := by
  have a := sparse c m k hL h hk
  have b := Nat.mul_le_mul_right L.length he
  rw [Nat.mul_comm e k, Nat.mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans b a) hk

/-! ### A random cell -/

/-- **Almost every cell.** Take all starts below `B` (for `B = 2 ^ m`: all rows on `m` cells). For `e ≥ 1` there are
fewer than `e` cells `c` in whose column at least the share `1 / e` of the starts repeats. So for a random row on `m`
cells and a random one of these cells the column repeats with probability at most `1 / m`. -/
theorem cells (B e : Nat) (he : 0 < e) {C : List Int} (hC : C.Nodup) (h : ∀ c, c ∈ C → ∃ L : List Nat, L.Nodup ∧
    B ≤ e * L.length ∧ ∀ z, z ∈ L → z ≠ 0 ∧ z < B ∧ Repeats z c) (hB : 0 < B) : C.length < e := by
  let g : Int → List Nat := fun c => if h' : c ∈ C then Classical.choose (h c h') else []
  have hg : ∀ c, c ∈ C → (g c).Nodup ∧ B ≤ e * (g c).length ∧ ∀ z, z ∈ g c → z ≠ 0 ∧ z < B ∧ Repeats z c := by
    intro c hc
    have := Classical.choose_spec (h c hc)
    simpa only [g, dite_eq_left hc] using this
  have nd : (C.flatMap g).Nodup := by
    refine nodup_flatMap hC (fun c hc => (hg c hc).1) fun a ha b hb z hz hz' => ?_
    have za := (hg a ha).2.2 z hz
    exact one_column za.1 za.2.2 ((hg b hb).2.2 z hz').2.2
  have le := nd.length_le_of_subset (l₂ := (List.range (B - 1)).map (· + 1)) fun z hz => by
    obtain ⟨c, hc, hz⟩ := List.mem_flatMap.1 hz
    have := (hg c hc).2.2 z hz
    exact List.mem_map.2 ⟨z - 1, List.mem_range.2 (by omega), by omega⟩
  rw [List.length_map, List.length_range] at le
  have sum : ∀ D : List Int, (∀ c, c ∈ D → c ∈ C) → D.length * B ≤ e * (D.flatMap g).length := by
    intro D
    induction D with
    | nil => simp
    | cons c D ih =>
      intro hD
      have a := (hg c (hD c (List.mem_cons_self ..))).2.1
      have b := ih fun d hd => hD d (List.mem_cons_of_mem _ hd)
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.mul_add]
      omega
  have a := sum C fun _ h => h
  have b := Nat.mul_le_mul_left e le
  refine Nat.lt_of_not_le fun c => ?_
  have d := Nat.mul_le_mul_right B c
  have : e * (B - 1) < e * B := Nat.mul_lt_mul_of_pos_left (by omega) he
  omega

/-! ### Why this argument stops at one half -/

/-- The cell in the middle of the support of a row, rounded down. -/
def Mid (x : Int → Bool) (c : Int) : Prop := ∃ lo hi, Span x lo hi ∧ c = (lo + hi) / 2

theorem mid_unique {x : Int → Bool} {c d : Int} (h : Mid x c) (h' : Mid x d) : c = d := by
  obtain ⟨l, r, s, rfl⟩ := h
  obtain ⟨l', r', s', rfl⟩ := h'
  rw [(span_unique s s').1, (span_unique s s').2]

theorem mid_translate {x : Int → Bool} (k : Int) {c : Int} (h : Mid x c) : Mid (translate k x) (c + k) := by
  obtain ⟨l, r, s, rfl⟩ := h
  exact ⟨l + k, r + k, translate_span k s, by omega⟩

theorem mid_evol {x : Int → Bool} (t : Nat) {c : Int} (h : Mid x c) : Mid (evol x t) c := by
  obtain ⟨l, r, s, rfl⟩ := h
  exact ⟨l - t, r + t, span_evol s t, by omega⟩

/-- The odd part of a number is unique. -/
theorem odd_part {u u' : Nat} (h : u % 2 = 1) (h' : u' % 2 = 1) :
    ∀ v w, 2 ^ v * u = 2 ^ w * u' → u = u' := by
  have e : ∀ v u : Nat, 2 ^ (v + 1) * u = 2 * (2 ^ v * u) := fun v u => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
  intro v
  induction v with
  | zero =>
    intro w hw
    cases w with
    | zero => simpa using hw
    | succ w => rw [e, Nat.pow_zero, Nat.one_mul] at hw; omega
  | succ v ih =>
    intro w hw
    cases w with
    | zero => rw [e, Nat.pow_zero, Nat.one_mul] at hw; omega
    | succ w => rw [e, e] at hw; exact ih w (by omega)

/-- The support of a shape `u` moved right by `v` cells. -/
theorem span_shape {u : Nat} (h : u % 2 = 1) (v : Nat) :
    Span (row (2 ^ v * u)) v (v + u.log2 : Nat) := by
  have bit : ∀ i : Nat, row (2 ^ v * u) i = (decide (v ≤ i) && u.testBit (i - v)) := by
    intro i; rw [row_nat, Nat.testBit_two_pow_mul]
  refine ⟨by omega, ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [bit]; simp [Nat.testBit_zero, h]
  · rw [bit, show v + u.log2 - v = u.log2 by omega, Nat.testBit_log2 (by omega)]; simp
  · rcases Int.lt_or_le p 0 with g | g
    · exact row_neg _ g
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le g
      rw [bit, decide_eq_false (by omega), Bool.false_and]
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
    rw [bit, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false]

/-- Every row that is not white has a midpoint. -/
theorem mid_exists {z : Nat} (h : z ≠ 0) : ∃ c, Mid (row z) c := by
  obtain ⟨u, hu, v, rfl⟩ := exists_shape z h
  exact ⟨_, _, _, span_shape hu v, rfl⟩

/-- **The midpoint.** `Mid` shares with "column `c` repeats" everything that the proof of `share` uses, and it
is kept by every tick (`mid_unique`, `mid_translate`, `mid_evol`). But it holds at the middle cell of `[-n, n]` (the
cell `n` of `2 * n + 1` cells) for `2 ^ (2 * n)` rows, one half, for every `n`. -/
theorem mid_half (n : Nat) : ∃ L : List Nat, L.Nodup ∧ L.length = 2 ^ (2 * n) ∧
    ∀ z, z ∈ L → z ≠ 0 ∧ z < 2 ^ (2 * n + 1) ∧ Mid (row z) n := by
  refine ⟨(List.range (2 ^ (2 * n))).map fun y => 2 ^ (n - (2 * y + 1).log2 / 2) * (2 * y + 1), ?_, by simp, ?_⟩
  · refine List.pairwise_map.2 (List.Pairwise.imp (fun {a b} ne e => ne ?_) List.nodup_range)
    have := odd_part (by omega) (by omega) _ _ e
    omega
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    have hy := List.mem_range.1 hy
    have w : (2 * y + 1).log2 < 2 * n + 1 := (Nat.log2_lt (by omega)).2 (by rw [Nat.pow_succ]; omega)
    have big := Nat.two_pow_pos (n - (2 * y + 1).log2 / 2)
    refine ⟨Nat.ne_of_gt (Nat.mul_pos big (by omega)), ?_, _, _, span_shape (by omega) _, by omega⟩
    refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self big) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Ruliology.CellularAutomata.Rule30HalfOfStarts
