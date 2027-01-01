module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# A machine on a ring of rows that contains Rule 30

Stack `h` copies of the line on a ring and let the two cells under the OR come from the two neighboring rows:
the new cell `(i, y)` is `(i - 1, y) XOR ((i, y - 1) OR (i + 1, y + 1))`, where the row `y` is read modulo `h`.
The start is one black cell at `(0, 0)`. `tower h t i y` is the cell after `t` ticks. For `h = 1` this is
Rule 30 (`tower_one`).

Let `h = 2 ^ k` with `k ≥ 1`.

* `tower_center`: `tower h (h n) 0 0` is the center `cell n 0` of Rule 30.
* `tower_left`: `tower h (h n + h / 2) 0 0` is its left neighbor `cell n (-1)`, for `n ≥ 1`.
* `not_periodic`: **the cell `(0, 0)` of the machine is not eventually periodic.**
* `tower_row`: after `h n` ticks the whole state is row `n` of Rule 30, with every cell stretched over `h` columns
  and placed on a slanted line; the first stretch left of the leading cell is white, and so is everything off the line.

**Proof.** Number the cells by the depth `d = t - i` and a layer `r` with `y = 3 r - 2 d`. Then a layer only reads
itself and the layer before it, through the map `x ↦ x (d - 1) OR x (d - 2)`. Two ticks on `2 m` layers are one tick on `m`
layers with this map applied twice (`double`). After `k` doublings one layer is left, and its map is the OR over the
depths `d - h, …, d - 2 h`. This is Rule 30 on a stretched row (`stretched`). The cell `(0, 0)` shows two neighboring
columns in turn, and Jen's theorem does the rest.

**Limits.** The statement says nothing about Problem 1: for `h = 1` the cell `(0, 0)` is the center itself, and the
proof needs the second column. At height 2 the next cell on the same row shows the center twice, so Problem 1
holds if and only if that cell is not eventually periodic (`problem1_iff_neighbor`). Heights that are not powers of two are not treated.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Tower
open Rule30Jen

/-- The machine on `h` rows, from one black cell. Rows are numbered modulo `h`. -/
def tower (h : Nat) : Nat → Int → Int → Bool
  | 0, i, y => decide (i = 0 ∧ (h : Int) ∣ y)
  | t + 1, i, y => xor (tower h t (i - 1) y) (tower h t i (y - 1) || tower h t (i + 1) (y + 1))

/-- The rows lie on a ring. -/
theorem tower_ring (h t : Nat) : ∀ i y, tower h t i (y + h) = tower h t i y := by
  induction t with
  | zero => intro i y; simp [tower, Int.dvd_add_left (Int.dvd_refl (h : Int))]
  | succ t ih =>
    intro i y
    simp only [tower, show y + (h : Int) - 1 = y - 1 + h by omega, show y + (h : Int) + 1 = y + 1 + h by omega, ih]

/-- One row is Rule 30. -/
theorem tower_one (t : Nat) : ∀ i y, tower 1 t i y = cell t i := by
  induction t with
  | zero => intro i y; simp [tower, cell]
  | succ t ih => intro i y; simp only [tower, ih, cell, rule]

/-! ### Layers -/

/-- Layers on a ring of length `m`; each adds the map `F` of the layer before it. -/
def run (F : (Int → Bool) → Int → Bool) (m : Int) : Nat → Int → Int → Bool
  | 0, r, d => decide (m ∣ r ∧ d = 0)
  | t + 1, r, d => xor (run F m t r d) (F (run F m t (r - 1)) d)

/-- Two cells of a layer. -/
def two (x : Int → Bool) (d : Int) : Bool := x (d - 1) || x (d - 2)

/-- The machine in layers, if the height is not divisible by three. -/
theorem tower_run {h : Nat} (h3 : ∀ r : Int, (h : Int) ∣ 3 * r → (h : Int) ∣ r) (t : Nat) :
    ∀ r d, tower h t (t - d) (3 * r - 2 * d) = run two h t r d := by
  induction t with
  | zero =>
    intro r d
    by_cases c : d = 0
    · subst c
      have : (h : Int) ∣ 3 * r ↔ (h : Int) ∣ r := ⟨h3 r, fun e => Int.dvd_mul_of_dvd_right e⟩
      simp [tower, run, this]
    · have : ¬ ((0 : Nat) : Int) - d = 0 := by omega
      simp [tower, run, c]
  | succ t ih =>
    intro r d
    have a := ih r d
    have b := ih (r - 1) (d - 1)
    have c := ih (r - 1) (d - 2)
    rw [show (t : Int) - (d - 1) = t - d + 1 by omega, show 3 * (r - 1) - 2 * (d - 1) = 3 * r - 2 * d - 1 by omega] at b
    rw [show (t : Int) - (d - 2) = t - d + 1 + 1 by omega, show 3 * (r - 1) - 2 * (d - 2) = 3 * r - 2 * d + 1 by omega] at c
    show _ = xor (run two h t r d) (run two h t (r - 1) (d - 1) || run two h t (r - 1) (d - 2))
    rw [tower, show ((t + 1 : Nat) : Int) - d - 1 = t - d by omega, show ((t + 1 : Nat) : Int) - d = t - d + 1 by omega,
      a, b, c]

/-- Two ticks on `2 m` layers are one tick on `m` layers with the map applied twice; the odd layers are then empty. -/
theorem double (F : (Int → Bool) → Int → Bool) (zero : F (fun _ => false) = fun _ => false) (m : Int) (t : Nat) :
    (∀ r, run F (2 * m) (2 * t) (2 * r) = run (fun x => F (F x)) m t r) ∧
      ∀ r, run F (2 * m) (2 * t) (2 * r + 1) = fun _ => false := by
  induction t with
  | zero =>
    refine ⟨fun r => funext fun d => ?_, fun r => funext fun d => ?_⟩
    · have : 2 * m ∣ 2 * r ↔ m ∣ r := Int.mul_dvd_mul_iff_left (by omega)
      simp [run, this]
    · have : ¬ 2 * m ∣ 2 * r + 1 := by rintro ⟨a, e⟩; rw [Int.mul_assoc] at e; omega
      simp [run, this]
  | succ t ih =>
    have a (r : Int) : run F (2 * m) (2 * t + 1) (2 * r) = run (fun x => F (F x)) m t r := by
      funext d; rw [run, show 2 * r - 1 = 2 * (r - 1) + 1 by omega, ih.2, zero, ih.1, Bool.xor_false]
    have b (r : Int) : run F (2 * m) (2 * t + 1) (2 * r + 1) = F (run (fun x => F (F x)) m t r) := by
      funext d; rw [run, show 2 * r + 1 - 1 = 2 * r by omega, ih.2, ih.1, Bool.false_xor]
    refine ⟨fun r => funext fun d => ?_, fun r => funext fun d => ?_⟩
    · rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, run, show 2 * r - 1 = 2 * (r - 1) + 1 by omega, a, b, run]
    · rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, run, show 2 * r + 1 - 1 = 2 * r by omega, b, a, Bool.xor_self]

/-- `F` is the OR over the depths `d - K, …, d - 2 K`. -/
def Window (K : Nat) (F : (Int → Bool) → Int → Bool) : Prop :=
  ∀ x d, F x d = true ↔ ∃ j : Int, K ≤ j ∧ j ≤ 2 * K ∧ x (d - j) = true

theorem Window.zero {K : Nat} {F : (Int → Bool) → Int → Bool} (w : Window K F) : F (fun _ => false) = fun _ => false :=
  funext fun d => Bool.eq_false_iff.2 fun e => by obtain ⟨_, _, _, e⟩ := (w _ d).1 e; cases e

theorem window_two : Window 1 two := fun x d => by
  rw [two, Bool.or_eq_true]
  constructor
  · rintro (e | e)
    · exact ⟨1, by omega, by omega, e⟩
    · exact ⟨2, by omega, by omega, e⟩
  · rintro ⟨j, h1, h2, e⟩
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · exact .inl e
    · exact .inr e

theorem Window.double {K : Nat} {F : (Int → Bool) → Int → Bool} (w : Window K F) : Window (2 * K) fun x => F (F x) := fun x d => by
  rw [w]
  constructor
  · rintro ⟨a, h1, h2, e⟩
    obtain ⟨b, h3, h4, e⟩ := (w _ _).1 e
    exact ⟨a + b, by omega, by omega, by rwa [show d - (a + b) = d - a - b by omega]⟩
  · rintro ⟨j, h1, h2, e⟩
    by_cases c : j ≤ 3 * K
    · exact ⟨K, by omega, by omega, (w _ _).2 ⟨j - K, by omega, by omega, by rwa [show d - K - (j - K) = d - j by omega]⟩⟩
    · exact ⟨2 * K, by omega, by omega, (w _ _).2 ⟨j - 2 * K, by omega, by omega, by rwa [show d - 2 * K - (j - 2 * K) = d - j by omega]⟩⟩

/-- After `k` doublings: `2 ^ k` ticks are one tick with a wide window, and the layers between are empty. -/
theorem doubles (k : Nat) : ∃ F, Window (2 ^ k) F ∧ (∀ m t r, run two (2 ^ k * m) (2 ^ k * t) (2 ^ k * r) = run F m t r) ∧
    ∀ m t r, ¬ (2 ^ k : Int) ∣ r → run two (2 ^ k * m) (2 ^ k * t) r = fun _ => false := by
  induction k with
  | zero => exact ⟨two, window_two, fun m t r => by simp, fun m t r h => absurd (by simp) h⟩
  | succ k ih =>
    obtain ⟨F, w, e, o⟩ := ih
    have hm (m : Int) : (2 : Int) ^ (k + 1) * m = 2 ^ k * (2 * m) := by rw [Int.pow_succ, Int.mul_assoc]
    have ht (t : Nat) : 2 ^ (k + 1) * t = 2 ^ k * (2 * t) := by rw [Nat.pow_succ, Nat.mul_assoc]
    refine ⟨fun x => F (F x), by rw [Nat.pow_succ, Nat.mul_comm]; exact w.double, fun m t r => ?_, fun m t r h => ?_⟩
    · rw [← (double F w.zero m t).1 r, ← e, hm, hm, ht]
    · rw [hm, ht]
      by_cases c : (2 ^ k : Int) ∣ r
      · obtain ⟨s, rfl⟩ := c
        have : s = 2 * (s / 2) + 1 := by
          have : ¬ s = 2 * (s / 2) := fun c => h ⟨s / 2, by rw [hm, ← c]⟩
          omega
        rw [e, this, (double F w.zero m t).2]
      · exact o _ _ _ c

/-! ### The stretched row -/

theorem right (n : Nat) : cell n n = true ∧ ∀ i : Int, n < i → cell n i = false := by
  induction n with
  | zero => exact ⟨rfl, fun i h => by simp [cell]; omega⟩
  | succ n ih =>
    refine ⟨?_, fun i h => ?_⟩
    · rw [cell, show ((n + 1 : Nat) : Int) - 1 = n by omega, ih.1, ih.2 _ (by omega), ih.2 _ (by omega)]; rfl
    · rw [cell, ih.2 _ (by omega), ih.2 _ (by omega), ih.2 _ (by omega)]; rfl

/-- Row `n` of Rule 30 read from its leading cell to the left, each cell stretched over `K` depths: the depth `d` shows the
cell `n - c` if `K (c - 1) < d ≤ K c`. Before the depth `K` only the leading cell, at depth 0, is black. -/
theorem stretched {K : Nat} (hK : 0 < K) {F : (Int → Bool) → Int → Bool} (w : Window K F) (n : Nat) : ∀ r : Int,
    (∀ d : Int, d < K → run F 1 n r d = decide (d = 0)) ∧
      ∀ c d : Int, K ≤ d → K * (c - 1) < d → d ≤ K * c → run F 1 n r d = cell n (n - c) := by
  induction n with
  | zero =>
    intro r
    refine ⟨fun d _ => by simp [run, Int.one_dvd], fun c d h1 _ h3 => ?_⟩
    have hc : 0 < c := Int.pos_of_mul_pos_right (show 0 < (K : Int) * c by omega) (by omega)
    have h4 : ¬ d = 0 := by omega
    have h5 : ¬ ((0 : Nat) : Int) - c = 0 := by omega
    simp only [run, cell, h4, h5, and_false]
  | succ n ih =>
    intro r
    have P := (ih (r - 1)).1
    have Q := (ih (r - 1)).2
    refine ⟨fun d h => ?_, fun c d h1 h2 h3 => ?_⟩
    · have : F (run F 1 n (r - 1)) d = false := Bool.eq_false_iff.2 fun e => by
        obtain ⟨j, hj, -, e⟩ := (w _ d).1 e
        rw [P _ (by omega)] at e
        have := of_decide_eq_true e
        omega
      rw [run, this, Bool.xor_false, (ih r).1 d h]
    · have hc : 0 < c := Int.pos_of_mul_pos_right (show 0 < (K : Int) * c by omega) (by omega)
      have e1 : (K : Int) * (c - 1) = K * c - K := by rw [Int.mul_sub, Int.mul_one]
      have e2 : (K : Int) * (c - 1 - 1) = K * c - K - K := by rw [Int.mul_sub, e1, Int.mul_one]
      have e3 : (K : Int) * (c - 1 - 1 - 1) = K * c - K - K - K := by rw [Int.mul_sub, e2, Int.mul_one]
      have key : F (run F 1 n (r - 1)) d = (cell n (n - (c - 1)) || cell n (n - (c - 1 - 1))) := by
        by_cases h4 : d ≤ 2 * K
        · have l : F (run F 1 n (r - 1)) d = true := (w _ d).2 ⟨d, h1, h4, by rw [Int.sub_self, P 0 (by omega)]; rfl⟩
          have : c < 3 := by
            refine Int.lt_of_not_ge fun h => ?_
            have := Int.mul_le_mul_of_nonneg_left (show (2 : Int) ≤ c - 1 by omega) (show (0 : Int) ≤ K by omega)
            omega
          rw [l]
          obtain rfl | rfl : c = 1 ∨ c = 2 := by omega
          · rw [show (n : Int) - (1 - 1) = n by omega, (right n).1]; rfl
          · rw [show (n : Int) - (2 - 1 - 1) = n by omega, (right n).1, Bool.or_true]
        · have h5 : 3 ≤ c := by
            refine Int.le_of_not_gt fun h => ?_
            have := Int.mul_le_mul_of_nonneg_left (show c ≤ 2 by omega) (show (0 : Int) ≤ K by omega)
            omega
          have h6 : 0 ≤ (K : Int) * (c - 1 - 1 - 1) := Int.mul_nonneg (by omega) (by omega)
          rw [Bool.eq_iff_iff, w, Bool.or_eq_true]
          constructor
          · rintro ⟨j, hj, hj', e⟩
            by_cases h7 : d - j < K
            · rw [P _ h7] at e
              have := of_decide_eq_true e
              omega
            · by_cases h8 : (K : Int) * (c - 1 - 1) < d - j
              · exact .inl (by rwa [Q (c - 1) _ (by omega) h8 (by omega)] at e)
              · exact .inr (by rwa [Q (c - 1 - 1) _ (by omega) (by omega) (by omega)] at e)
          · rintro (e | e)
            · exact ⟨K, by omega, by omega, by rwa [Q (c - 1) _ (by omega) (by omega) (by omega)]⟩
            · refine ⟨d - K * (c - 1 - 1), by omega, by omega, ?_⟩
              rwa [Q (c - 1 - 1) _ (by omega) (by omega) (by omega)]
      rw [run, key, (ih r).2 c d h1 h2 h3, cell, rule, show ((n + 1 : Nat) : Int) - c - 1 = n - c by omega,
        show ((n + 1 : Nat) : Int) - c = n - (c - 1) by omega, show (n : Int) - (c - 1) + 1 = n - (c - 1 - 1) by omega]

/-! ### The machine -/

theorem three_dvd (k : Nat) (r : Int) (h : ((2 ^ k : Nat) : Int) ∣ 3 * r) : ((2 ^ k : Nat) : Int) ∣ r := by
  have a : 2 ^ k ∣ 3 * r.natAbs := by
    have := Int.natAbs_dvd_natAbs.2 h
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have c : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left k (by decide)
  exact Int.natAbs_dvd_natAbs.1 (by rw [Int.natAbs_natCast]; exact c.dvd_of_dvd_mul_left a)

theorem tower_mod (h t : Nat) (i y : Int) : ∀ a : Nat, tower h t i (y + h * a) = tower h t i y
  | 0 => by simp
  | a + 1 => by
    rw [show y + (h : Int) * ((a + 1 : Nat) : Int) = y + h * a + h by rw [Int.natCast_succ, Int.mul_add, Int.mul_one]; omega,
      tower_ring, tower_mod h t i y a]

/-- **The whole state after `2 ^ k n` ticks.** The cells of the depth `d` lie on the lines `3 r - 2 d`. Only the lines with `r` divisible by
`2 ^ k`, which are one line of the ring, hold black cells, and there stands row `n` of Rule 30, stretched. -/
theorem tower_row (k n : Nat) (r : Int) :
    (¬ (2 ^ k : Int) ∣ r → ∀ d, tower (2 ^ k) (2 ^ k * n) ((2 ^ k * n : Nat) - d) (3 * r - 2 * d) = false) ∧
    (∀ d < ((2 ^ k : Nat) : Int), tower (2 ^ k) (2 ^ k * n) ((2 ^ k * n : Nat) - d) (3 * (2 ^ k * r) - 2 * d) = decide (d = 0)) ∧
    ∀ c d, ((2 ^ k : Nat) : Int) ≤ d → ((2 ^ k : Nat) : Int) * (c - 1) < d → d ≤ ((2 ^ k : Nat) : Int) * c →
      tower (2 ^ k) (2 ^ k * n) ((2 ^ k * n : Nat) - d) (3 * (2 ^ k * r) - 2 * d) = cell n (n - c) := by
  obtain ⟨F, w, e, o⟩ := doubles k
  have hm : ((2 ^ k : Nat) : Int) = 2 ^ k * 1 := by rw [Int.natCast_pow, Int.mul_one]; rfl
  have s := stretched (Nat.two_pow_pos k) w n r
  refine ⟨fun h d => ?_, fun d h => ?_, fun c d h1 h2 h3 => ?_⟩
  · rw [tower_run (three_dvd k), hm, o _ _ _ h]
  · rw [tower_run (three_dvd k), hm, e, s.1 d h]
  · rw [tower_run (three_dvd k), hm, e, s.2 c d h1 h2 h3]

/-- The cell `(0, 0)` of the machine of height `2 ^ k` is the center of Rule 30 at the ticks `2 ^ k n`. -/
theorem tower_center (k n : Nat) : tower (2 ^ k) (2 ^ k * n) 0 0 = cell n 0 := by
  have h := tower_mod (2 ^ k) (2 ^ k * n) 0 (-2 * (2 ^ k * n : Nat)) (2 * n)
  rw [show -2 * ((2 ^ k * n : Nat) : Int) + ((2 ^ k : Nat) : Int) * ((2 * n : Nat) : Int) = 0 by
    rw [← Int.natCast_mul, Nat.mul_left_comm]; omega] at h
  have z : (3 : Int) * (2 ^ k * 0) - 2 * (2 ^ k * n : Nat) = -2 * (2 ^ k * n : Nat) := by omega
  have q := (tower_row k n 0).2
  rw [h]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := q.1 0 (by have := Nat.two_pow_pos k; omega)
    simpa [cell] using this
  · have a := Nat.le_mul_of_pos_right (2 ^ k) hn
    have b := Nat.two_pow_pos k
    have := q.2 n (2 ^ k * n : Nat) (by omega) (by rw [Int.mul_sub, Int.natCast_mul]; omega) (by rw [Int.natCast_mul]; omega)
    rwa [z, Int.sub_self, Int.sub_self] at this

/-- An odd number of half rounds later the first layer has not changed. -/
theorem half (k n : Nat) : ∃ G, Window (2 ^ (k + 1)) G ∧
    ∀ d, run two ((2 ^ (k + 1) : Nat) : Int) (2 ^ k * (2 * n + 1)) 0 d = run G 1 n 0 d := by
  obtain ⟨F, w, e, -⟩ := doubles k
  refine ⟨fun x => F (F x), by rw [Nat.pow_succ, Nat.mul_comm]; exact w.double, fun d => ?_⟩
  have a := e 2 (2 * n + 1) 0
  have b := double F w.zero 1 n
  have b' := b.1 0
  rw [Int.mul_zero] at a b'
  rw [show ((2 ^ (k + 1) : Nat) : Int) = 2 ^ k * 2 by rw [Int.natCast_pow, Int.pow_succ]; rfl, a, run,
    show (0 : Int) - 1 = 2 * (-1) + 1 by omega]
  show xor (run F (2 * 1) (2 * n) 0 d) (F (run F (2 * 1) (2 * n) (2 * (-1) + 1)) d) = _
  rw [b.2, w.zero, Bool.xor_false, b']

/-- At height `2 ^ (k + 1)`, half a round after the tick `2 ^ (k + 1) n`, the same cell is the left neighbor of the center. -/
theorem tower_left (k n : Nat) (hn : 1 ≤ n) : tower (2 ^ (k + 1)) (2 ^ (k + 1) * n + 2 ^ k) 0 0 = cell n (-1) := by
  obtain ⟨G, w, e⟩ := half k n
  have t : 2 ^ (k + 1) * n + 2 ^ k = 2 ^ k * (2 * n + 1) := by rw [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_one]
  have p := Nat.two_pow_pos k
  have pp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have a := Nat.le_mul_of_pos_right (2 ^ (k + 1)) hn
  have h := tower_mod (2 ^ (k + 1)) (2 ^ k * (2 * n + 1)) 0 (-2 * (2 ^ k * (2 * n + 1) : Nat)) (2 * n + 1)
  rw [show -2 * ((2 ^ k * (2 * n + 1) : Nat) : Int) + ((2 ^ (k + 1) : Nat) : Int) * ((2 * n + 1 : Nat) : Int) = 0 by
    rw [pp, ← Int.natCast_mul, Nat.mul_assoc]; omega] at h
  have q := tower_run (three_dvd (k + 1)) (2 ^ k * (2 * n + 1)) 0 (2 ^ k * (2 * n + 1) : Nat)
  rw [Int.sub_self, show (3 : Int) * 0 - 2 * (2 ^ k * (2 * n + 1) : Nat) = -2 * (2 ^ k * (2 * n + 1) : Nat) by omega] at q
  rw [t, h, q, e, (stretched (Nat.two_pow_pos (k + 1)) w n 0).2 (n + 1) _ (by omega)
    (by rw [show (n : Int) + 1 - 1 = n by omega, ← Int.natCast_mul]; omega)
    (by rw [Int.mul_add, Int.mul_one, ← Int.natCast_mul]; omega)]
  congr 1; omega

/-- A subsequence with constant steps. -/
theorem sub {f : Nat → Bool} (h : EventuallyPeriodic f) {a : Nat} (ha : 0 < a) (b : Nat) : EventuallyPeriodic fun n => f (a * n + b) := by
  obtain ⟨T, P, hP, h⟩ := h
  refine ⟨T, P, hP, fun n hn => ?_⟩
  have := Nat.le_mul_of_pos_left n ha
  show f (a * (n + P) + b) = _
  rw [show a * (n + P) + b = a * n + b + a * P by rw [Nat.mul_add]; omega]
  exact periodic_mul h a _ (by omega)

/-- **The cell where the black cell stood is not eventually periodic**, for every height `2, 4, 8, …`. -/
theorem not_periodic (k : Nat) : ¬ EventuallyPeriodic fun t => tower (2 ^ (k + 1)) t 0 0 := by
  intro h
  refine not_adjacent (-1) ?_ ?_
  · obtain ⟨T, P, hP, e⟩ := sub h (Nat.two_pow_pos (k + 1)) (2 ^ k)
    refine ⟨T + 1, P, hP, fun n hn => ?_⟩
    have := e n (by omega)
    simpa only [tower_left k _ (show 1 ≤ n + P by omega), tower_left k n (by omega)] using this
  · show EventuallyPeriodic fun t => cell t 0
    simpa only [Nat.add_zero, tower_center] using sub h (Nat.two_pow_pos (k + 1)) 0

/-- At height 2 the next cell of the same row shows the center, every color twice. -/
theorem neighbor (t : Nat) (ht : 4 ≤ t) : tower 2 t 1 0 = cell (t / 2) 0 := by
  have q := tower_run (three_dvd 1) t 0 ((t - 1 : Nat) : Int)
  have h := tower_mod 2 t 1 (-2 * ((t - 1 : Nat) : Int)) (t - 1)
  rw [show -2 * ((t - 1 : Nat) : Int) + ((2 : Nat) : Int) * ((t - 1 : Nat) : Int) = 0 by omega] at h
  rw [show (t : Int) - ((t - 1 : Nat) : Int) = 1 by omega, show (3 : Int) * 0 - 2 * ((t - 1 : Nat) : Int) = -2 * ((t - 1 : Nat) : Int) by omega] at q
  have q' : tower 2 t 1 0 = run two 2 t 0 ((t - 1 : Nat) : Int) := h.trans q
  have fin {G} (w : Window 2 G) : run G 1 (t / 2) 0 ((t - 1 : Nat) : Int) = cell (t / 2) 0 := by
    rw [(stretched (by omega) w (t / 2) 0).2 (t / 2 : Nat) _ (by omega) (by omega) (by omega), Int.sub_self]
  rw [q']
  rcases Nat.mod_two_eq_zero_or_one t with c | c
  · have b := (double two window_two.zero 1 (t / 2)).1 0
    rw [show 2 * (t / 2) = t by omega] at b
    exact (congrFun b _).trans (fin window_two.double)
  · obtain ⟨G, w, e⟩ := half 0 (t / 2)
    have := e ((t - 1 : Nat) : Int)
    rw [show 2 ^ 0 * (2 * (t / 2) + 1) = t by omega] at this
    exact this.trans (fin w)

/-- So the question for that cell is Problem 1 itself. -/
theorem neighbor_iff : EventuallyPeriodic (fun t => tower 2 t 1 0) ↔ EventuallyPeriodic fun t => cell t 0 := by
  constructor
  · intro h
    obtain ⟨T, P, hP, e⟩ := sub h (show 0 < 2 by omega) 0
    refine ⟨T + 2, P, hP, fun n hn => ?_⟩
    have := e n (by omega)
    simp only [neighbor _ (show 4 ≤ 2 * (n + P) + 0 by omega), neighbor _ (show 4 ≤ 2 * n + 0 by omega)] at this
    rwa [show (2 * (n + P) + 0) / 2 = n + P by omega, show (2 * n + 0) / 2 = n by omega] at this
  · rintro ⟨T, P, hP, e⟩
    refine ⟨2 * T + 4, 2 * P, by omega, fun t ht => ?_⟩
    show tower 2 (t + 2 * P) 1 0 = tower 2 t 1 0
    rw [neighbor _ (by omega), neighbor _ (by omega), show (t + 2 * P) / 2 = t / 2 + P by omega]
    exact e _ (by omega)

/-- Problem 1, read off the machine of height 2. -/
theorem problem1_iff_neighbor : Rule30Prize.Problem1 ↔ ¬ EventuallyPeriodic fun t => tower 2 t 1 0 :=
  not_congr neighbor_iff.symm

end Ruliology.CellularAutomata.Rule30Tower
