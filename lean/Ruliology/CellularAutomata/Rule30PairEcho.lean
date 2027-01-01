module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30NinetyWest
public import Ruliology.CellularAutomata.Rule30PowerResidues
public import Ruliology.CellularAutomata.Rule30SlabHistoryBands

/-!
# The left half sends back the pairs of the center: what a repeating center must look like

Two machines. In `Three`, the cells left of `-1` follow Rule 90, the cells `-1`, `0`, `1` follow Rule 30, and nothing is assumed about the cells from `2` on.
In `Full`, all cells from `-1` on follow Rule 30. The left half is white at the start, the right half is arbitrary. Neither machine is Rule 30, and nothing here
decides Problem 1.

* `pair_echo` (`Three`): the left neighbor of the center is the xor of the black pairs of the center (two consecutive black ticks) at the delays `1, 2, 4, 8, …`.
* `no_period_pow` (`Three`): let `p > 1` be odd, let every number that `p` does not divide be a power of two or minus a power of two modulo `p`, and let none of
  `2^1, …, 2^(2a)` be `1` modulo `p`. If the center has period `2^a p` from some tick on, it is white at every tick. The same holds for all periods `2^a p^e`, if
  some power of two is `1` modulo `p` but not modulo `p^2`. Examples: `2^a 19^e` for `a ≤ 8` and `2^a 103^e` for `a ≤ 25`.
* `settle` (`Three`): let `P = 2^v o` with `o` odd. The two rules of `Word` hold from level `v` on, not only from some late level on.
* `no_odd_period`, `no_power_of_two` (`Three`): if the center has an odd period, or a period `2^a`, from some tick on, it is white at every tick, with no
  other condition on the period.
* `quiet_burst_quiet`: beside Rule 30 on the cells `0, 1, 2, …`, from any start: if cell `0` and its left neighbor are white for `2^(80 w)` ticks, and again for
  `2^(80 w)` ticks after `w` more ticks, they are white in between.
* `no_nested_explicit` (`Full`): let the center have period `2^a N` from some tick on, with any `N`, and let its black pairs from then on stand in the first `w + 1`
  places of the blocks of length `2^a`. If `a ≥ 80 w + 83`, the center is white at every tick.
* `repeating_center` (`Full`): the two results together. If the first row is not white everywhere and the center has period `2^a N` from some tick on, then
  one of `2^1, …, 2^(2a)` is `1` modulo `p` when `N` is `p` or a power of `p` of the kind above, and for every `N` the black pairs do not all stand near the beginnings of the blocks.

Not decided for `Full`: a repeating center with few blocks and pairs spread over the blocks, for example period `3 * 2^a` in general. For `Three` the period
`3 * 2^9` occurs (`Rule30ThreeRepeats`).

**Method.** (1) Many blocks. A repeating word hears its own pairs at the delays `2^i`. At a black center the right neighbor has no influence, so no delayed pair falls
on a black cell (`avoid`). At a run of pairs, the first quiet cell after it has to be supported by a delayed pair (`support`). Rows modulo `2^a` that differ by plus
or minus a power of two exclude each other, so their supporting pairs need different places. In every class of rows modulo `p` some row hears nothing from far
(`quiet`): otherwise the disturbances form a square table with an odd side, in which rows, columns and diagonals have the same even sum, and its lower half would be
even and odd at once (`Rule30PowerResidues.triangle`). So the row of the run and the classes of `2^0, 2^1, …` need different places near the run, and there are only `2 a + 1` (`few_classes`). (2) Clustered pairs. Half a block after a cluster the left neighbor hears it again, and it hears
nothing for a long time before and after. So cell `0` and its left neighbor are quiet, then not quiet for a short time, then quiet. At the last tick of the burst
the cells `0, 1, 2, …` are black over a long stretch (`black_before`), and a long white run right before a wide black stretch is impossible by
`Rule30SlabHistoryBands.white_run_before_black_slab`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PairEcho

open Rule30Jen (rule nodup_map_of_inj)
open Rule30Realization (evol)
open Rule30ZeroBoundaryBarriers (evol_shift_all)
open Rule30AgedLeftDiagonals (resetAge)
open Rule30SlabHistoryBands (white_run_before_black_slab)
open Rule30NinetyWest (first per_mul sum sum_congr)
open Rule30PowerResidues

/-! ### Sums of copies -/

/-- xor of `f (t - 2^i)` for `i < k` -/
def S (f : Int → Bool) : Nat → Int → Bool
  | 0, _ => false
  | k+1, t => xor (S f k t) (f (t - 2^k))

theorem S_xor (f g : Int → Bool) (k t) : S (fun s => xor (f s) (g s)) k t = xor (S f k t) (S g k t) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [S, ih]; cases S f k t <;> cases S g k t <;> cases f (t - 2^k) <;> cases g (t - 2^k) <;> rfl

theorem S_shift (f : Int → Bool) (h : Int) (k t) : S (fun s => f (s - h)) k t = S f k (t - h) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [S, ih]; congr 2; omega

theorem S_congr {f g : Int → Bool} {k : Nat} {t : Int} (h : ∀ i, i < k → f (t - 2^i) = g (t - 2^i)) : S f k t = S g k t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [S, S, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem S_false {f : Int → Bool} {k : Nat} {t : Int} (h : ∀ i, i < k → f (t - 2^i) = false) : S f k t = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [S, ih (fun i hi => h i (by omega)), h k (by omega)]; rfl

theorem S_true {f : Int → Bool} {k : Nat} {t : Int} (h : S f k t = true) : ∃ i, i < k ∧ f (t - 2^i) = true := by
  refine Classical.byContradiction fun c => ?_
  rw [S_false fun i hi => by cases e : f (t - 2^i) with | false => rfl | true => exact (c ⟨i, hi, e⟩).elim] at h; cases h

/-- the square of the sum: only the first and the last copy change -/
theorem S_S (f : Int → Bool) (k t) : S (S f k) k t = xor (S f k t) (xor (f (t-1)) (f (t - 2^k))) := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    have e : S (S f (k+1)) k t = xor (S (S f k) k t) (S f k (t - 2^k)) := by
      rw [show S f (k+1) = fun s => xor (S f k s) (f (s - 2^k)) from rfl, S_xor (S f k) (fun s => f (s - 2^k)), S_shift]
    rw [S, e, ih, S, S, show t - 2^k - 2^k = t - 2^(k+1) by rw [Int.pow_succ]; omega]
    cases S f k t <;> cases S f k (t - 2^k) <;> cases f (t-1) <;> cases f (t - 2^k) <;> cases f (t - 2^(k+1)) <;> rfl

theorem S_ext {f : Int → Bool} (z : ∀ t, t < 0 → f t = false) {k l : Nat} (h : k ≤ l) {t : Int} (ht : t < 2^k) : S f l t = S f k t := by
  induction l with
  | zero => rw [show k = 0 by omega]
  | succ l ih =>
    rcases Nat.lt_or_ge l k with c | c
    · rw [show k = l+1 by omega]
    · have : (2:Int)^k ≤ 2^l := by exact_mod_cast Nat.pow_le_pow_right (by decide) c
      rw [S, ih c, z _ (by omega), Bool.xor_false]

/-! ### The machine -/

/-- Rule 90 left of `-1`, Rule 30 at the cells `-1`, `0` and `1`. Nothing is assumed about the cells from `2` on. -/
structure Three (x : Nat → Int → Bool) : Prop where
  west : ∀ t p, p < -1 → x (t+1) p = xor (x t (p-1)) (x t (p+1))
  left : ∀ t, x (t+1) (-1) = xor (x t (-2)) (x t (-1) || x t 0)
  zero : ∀ t, x (t+1) 0 = xor (x t (-1)) (x t 0 || x t 1)
  one : ∀ t, x (t+1) 1 = xor (x t 0) (x t 1 || x t 2)

variable {x : Nat → Int → Bool}

/-- a column, white before tick `0` -/
def col (x : Nat → Int → Bool) (p t : Int) : Bool := if t < 0 then false else x t.toNat p

theorem col_neg {p t : Int} (h : t < 0) : col x p t = false := ite_eq_left h
theorem col_nat (p : Int) (t : Nat) : col x p t = x t p := by unfold col; rw [ite_eq_right (by omega)]; rfl
theorem col_succ {p t : Int} (h : 0 ≤ t) : col x p (t+1) = x (t.toNat+1) p := by
  unfold col; rw [ite_eq_right (by omega)]; congr 1; omega
theorem col_eq {p t : Int} (h : 0 ≤ t) : col x p t = x t.toNat p := ite_eq_right (by omega)

theorem west' (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (t : Int) (i : Nat) (hi : 1 ≤ i) :
    col x (-1-(i:Int)) (t+1) = xor (col x (-1-((i-1 : Nat):Int)) t) (col x (-1-((i+1 : Nat):Int)) t) := by
  by_cases h : 0 ≤ t
  · rw [col_succ h, col_eq h, col_eq h, m.west _ _ (by omega), Bool.xor_comm]; congr 2 <;> omega
  · rw [col_neg (t := t) (by omega), col_neg (t := t) (by omega)]
    by_cases e : t + 1 = 0
    · rw [e]; show x 0 _ = false; exact white _ (by omega)
    · rw [col_neg (by omega)]; rfl

theorem jump (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (k i : Nat) (t : Int) :
    col x (-1-((i+2^k : Nat):Int)) (t+2^k) = xor (col x (-1-(i:Int)) t) (col x (-1-((i+2*2^k : Nat):Int)) t) := by
  induction k generalizing t i with
  | zero =>
    have := west' m white t (i+1) (by omega)
    rw [show (2:Int)^0 = 1 from rfl, show i+2^0 = i+1 from rfl, show i+2*2^0 = i+1+1 from rfl, this]; rfl
  | succ k ih =>
    have a := ih (i+2^k) (t+2^k)
    have b := ih i t
    have c := ih (i+2*2^k) t
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    have p' : (2:Int)^(k+1) = 2^k + 2^k := by rw [Int.pow_succ]; omega
    rw [p', ← Int.add_assoc, show i+2^(k+1) = i+2^k+2^k by omega, a, b, show i+2^k+2*2^k = i+2*2^k+2^k by omega, c,
      show i+2*2^k+2*2^k = i+2*2^(k+1) by omega]
    cases col x (-1-(i:Int)) t <;> cases col x (-1-((i+2*2^k : Nat):Int)) t <;> cases col x (-1-((i+2*2^(k+1) : Nat):Int)) t <;> rfl

theorem sum_left (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (k : Nat) (t : Int) :
    S (col x (-1)) (k+1) (t+1) = xor (col x (-1) t) (xor (col x (-2) t) (col x (-1-((2^k : Nat):Int)) (t+1-2^k))) := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    have p' : (2:Int)^(k+1) = 2^k + 2^k := by rw [Int.pow_succ]; omega
    have j := jump m white k 0 (t+1-2^(k+1))
    rw [show t+1-2^(k+1)+2^k = t+1-2^k by omega, Nat.zero_add, Nat.zero_add, ← p, show -1-((0:Nat):Int) = -1 by omega] at j
    rw [S, ih, j]
    cases col x (-1) t <;> cases col x (-2) t <;> cases col x (-1) (t+1-2^(k+1)) <;> cases col x (-1-((2^(k+1) : Nat):Int)) (t+1-2^(k+1)) <;> rfl

/-- two consecutive black ticks of the center -/
def two (c : Int → Bool) (t : Int) : Bool := c t && c (t+1)

theorem two_neg {t : Int} (h : t < 0) : two (col x 0) t = false := by unfold two; rw [col_neg h]; rfl

theorem left' (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (t : Int) :
    col x (-1) (t+1) = xor (col x (-2) t) (xor (col x (-1) t) (two (col x 0) t)) := by
  by_cases h : 0 ≤ t
  · unfold two; rw [col_succ h, col_succ h, col_eq h, col_eq h, col_eq h, m.left, m.zero]
    cases x t.toNat (-2) <;> cases x t.toNat (-1) <;> cases x t.toNat 0 <;> cases x t.toNat 1 <;> rfl
  · rw [two_neg (by omega), col_neg (t := t) (by omega), col_neg (t := t) (by omega)]
    by_cases e : t + 1 = 0
    · rw [e]; show x 0 _ = false; exact white _ (by omega)
    · rw [col_neg (by omega)]; rfl

/-- **The left neighbor only hears black pairs.** It is the xor of the black pairs of the center at the delays `1, 2, 4, 8, …`. -/
theorem pair_echo (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (k : Nat) (t : Int) (ht : t < 2^k) :
    col x (-1) t = S (two (col x 0)) k t := by
  have neg0 : ∀ t : Int, t < 0 → ∀ k : Nat, col x (-1) t = S (two (col x 0)) k t := by
    intro t h k; rw [col_neg h]; refine (S_false fun i _ => two_neg ?_).symm
    have : (0:Int) < 2^i := Int.pow_pos (by decide)
    omega
  have key : ∀ n : Nat, ∀ t : Int, t < n → ∀ k : Nat, t < 2^k → col x (-1) t = S (two (col x 0)) k t := by
    intro n; induction n with
    | zero => intro t h k _; exact neg0 t (by omega) k
    | succ n ih =>
      intro t h k hk
      by_cases neg : t < 0
      · exact neg0 t neg k
      have p' : (2:Int)^(k+1) = 2^k + 2^k := by rw [Int.pow_succ]; omega
      have a := sum_left m white k (t-1)
      have b := left' m white (t-1)
      rw [show t - 1 + 1 = t by omega] at a b
      rw [col_neg (t := t - 2^k) (by omega)] at a
      have c : S (col x (-1)) (k+1) t = S (S (two (col x 0)) (k+1)) (k+1) t := S_congr fun i _ => by
        have : (0:Int) < 2^i := Int.pow_pos (by decide)
        exact ih _ (by omega) _ (by omega)
      rw [c, S_S, two_neg (t := t - 2^(k+1)) (by omega), S_ext (fun _ => two_neg) (Nat.le_succ k) hk] at a
      rw [b]; revert a
      cases col x (-2) (t-1) <;> cases col x (-1) (t-1) <;> cases two (col x 0) (t-1) <;> cases S (two (col x 0)) k t <;> simp
  exact key (t.toNat+1) t (by omega) k ht

/-! ### A repeating center -/

/-- What a repeating center `c` with period `P` satisfies at every level `k ≥ k1`. -/
structure Word (P : Nat) (c : Int → Bool) (k1 : Nat) : Prop where
  pos : 0 < P
  per : ∀ a, c (a+P) = c a
  black : ∀ k a, k1 ≤ k → c a = true → S (two c) k a = !c (a+1)
  mono : ∀ k a, k1 ≤ k → c a = false → c (a+1) = false → xor (S (two c) k a) (c (a+1)) = true →
    xor (S (two c) k (a+1)) (c (a+1+1)) = true

variable {P : Nat} {c : Int → Bool} {k1 : Nat}

theorem two_per (per : ∀ a, c (a+P) = c a) (a q : Int) : two c (a + P*q) = two c a := by
  unfold two; rw [per_mul per, show a + P*q + 1 = a + 1 + P*q by omega, per_mul per]

theorem S_per (per : ∀ a, c (a+P) = c a) (k : Nat) (a q : Int) : S (two c) k (a + P*q) = S (two c) k a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [S, S, ih, show a + P*q - 2^k = a - 2^k + P*q by omega, two_per per]

/-- a copy of a pair falls on white -/
theorem avoid (d : Word P c k1) {k : Nat} (hk : k1 ≤ k) {a : Int} (b : c a = true) : two c (a - 2^k) = false := by
  have h1 := d.black k a hk b
  have h2 := d.black (k+1) a (by omega) b
  rw [S, h1] at h2; revert h2; cases c (a+1) <;> cases two c (a - 2^k) <;> simp

/-- a repeating center that is not white has a pair, and a last cell of a run of pairs -/
theorem last_pair (d : Word P c k1) {a : Int} (b : c a = true) : ∃ e, two c e = true ∧ two c (e+1) = false := by
  have ex : ∃ a, two c a = true := by
    cases h : c (a+1) with
    | true => exact ⟨a, by unfold two; rw [b, h]; rfl⟩
    | false => have := d.black k1 a (Nat.le_refl _) b
               rw [h] at this; obtain ⟨i, _, h⟩ := S_true this; exact ⟨_, h⟩
  obtain ⟨a, ha⟩ := ex
  refine Classical.byContradiction fun no => ?_
  have all : ∀ n : Nat, two c (a+n) = true := by
    intro n; induction n with
    | zero => simpa using ha
    | succ n ih =>
      cases h : two c (a + ((n+1 : Nat):Int)) with
      | true => rfl
      | false => exact (no ⟨_, ih, by rw [← h]; congr 1; omega⟩).elim
  have h1 := all (2^k1)
  have h2 := avoid d (Nat.le_refl k1) (a := a + ((2^k1 : Nat):Int)) (by unfold two at h1; revert h1; cases c (a + ((2^k1 : Nat):Int)) <;> simp)
  rw [show a + ((2^k1 : Nat):Int) - 2^k1 = a by rw [Int.natCast_pow]; show a + 2^k1 - 2^k1 = a; omega, ha] at h2; cases h2

/-- **Every copy of a run of pairs needs another pair.** `e` is the last pair of a run and `2^k` a steady delay. Then one of the two cells after the landing
place hears a pair from a smaller delay, or the second one starts a pair itself. -/
theorem support (d : Word P c k1) {k : Nat} (hk : k1 ≤ k) {e : Int} (h : two c e = true) (h' : two c (e+1) = false) :
    S (two c) k (e+1+2^k) = true ∨ (c (e+2+2^k) = true ∧ S (two c) k (e+2+2^k) = true) ∨ two c (e+2+2^k) = true := by
  have w0 : c (e+2^k) = false := by
    cases b : c (e+2^k) with
    | false => rfl
    | true => have := avoid d hk b; rw [show e + 2^k - 2^k = e by omega, h] at this; cases this
  -- the second cell is black if the first one hears nothing
  have key : S (two c) k (e+1+2^k) = false → c (e+2+2^k) = true := by
    intro s
    cases b : c (e+1+2^k) with
    | true => have := d.black k _ hk b
              rw [s, show e+1+2^k+1 = e+2+2^k by omega] at this; revert this; cases c (e+2+2^k) <;> simp
    | false =>
      have e1 : e + 2^k + 1 = e+1+2^k := by omega
      have e2 : e+1+2^k+1 = e+2+2^k := by omega
      have m1 := d.mono k (e+2^k) hk w0 (by rw [e1]; exact b)
      have m2 := d.mono (k+1) (e+2^k) (by omega) w0 (by rw [e1]; exact b)
      rw [S, S, show e + 2^k - 2^k = e by omega, h, show e + 2^k + 1 - 2^k = e+1 by omega, h', e1, e2, s, b] at m2
      rw [e1, e2, s, b] at m1
      revert m1 m2; cases S (two c) k (e+2^k) <;> cases c (e+2+2^k) <;> simp
  cases s : S (two c) k (e+1+2^k) with
  | true => exact Or.inl rfl
  | false =>
    right; have b := key s
    have := d.black k _ hk b
    cases b2 : c (e+2+2^k+1) with
    | true => right; unfold two; rw [b, b2]; rfl
    | false => left; exact ⟨b, by rw [this, b2]; rfl⟩

variable {p a N : Nat}

theorem two_black {t : Int} (h : two c t = true) : c t = true := by unfold two at h; revert h; cases c t <;> simp
theorem two_next {t : Int} (h : two c t = true) : c (t+1) = true := by unfold two at h; revert h; cases c t <;> simp

/-! ### All levels from the power of two in the period on -/

/-- xor of `f (t - 2^(k+i))` for `i < l` -/
def Tail (f : Int → Bool) (k : Nat) : Nat → Int → Bool
  | 0, _ => false
  | l+1, t => xor (Tail f k l t) (f (t - 2^(k+l)))

theorem S_add (f : Int → Bool) (k l : Nat) (t : Int) : S f (k+l) t = xor (S f k t) (Tail f k l t) := by
  induction l with
  | zero => simp [Tail]
  | succ l ih => rw [show k + (l+1) = (k+l)+1 by omega, S, ih, Tail, Bool.xor_assoc]

/-- a doubling that returns: `2^(i+d)` and `2^i` agree modulo `2^v o` from `i = v` on -/
theorem back (v : Nat) {o : Nat} (odd : o % 2 = 1) : ∃ d, 0 < d ∧ ∀ i, v ≤ i → ∃ q : Int, (2:Int)^(i+d) = 2^i + ((2^v*o : Nat):Int) * q := by
  obtain ⟨d, d0, q, hq⟩ := pow_one odd 1
  refine ⟨d, d0, fun n hn => ⟨((2^(n-v)*q : Nat):Int), ?_⟩⟩
  have : 2^(n+d) = 2^n + 2^v*o*(2^(n-v)*q) := by
    have p : 2^n = 2^v*2^(n-v) := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.pow_add, hq, Nat.mul_add, Nat.mul_one]; congr 1
    rw [p]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact_mod_cast this

theorem level (P : Nat) {c : Int → Bool} (per : ∀ a, c (a+P) = c a) {v o : Nat} (hP : P = 2^v*o) (odd : o % 2 = 1) :
    ∃ d, 0 < d ∧ ∀ k, v ≤ k → ∀ m t, S (two c) (k + m*(d+d)) t = S (two c) k t := by
  obtain ⟨d, d0, h⟩ := back v odd
  have one : ∀ i, v ≤ i → ∀ t, two c (t - 2^(i+d)) = two c (t - 2^i) := fun i hi t => by
    obtain ⟨q, e⟩ := h i hi
    rw [e, show t - (2^i + ((2^v*o : Nat):Int)*q) = t - 2^i + (P:Int)*(-q) by rw [hP, Int.mul_neg]; omega, two_per per]
  have tail : ∀ k, v ≤ k → ∀ l t, Tail (two c) (k+d) l t = Tail (two c) k l t := fun k hk l t => by
    induction l with
    | zero => rfl
    | succ l ih => rw [Tail, Tail, ih, show k+d+l = k+l+d by omega, one _ (by omega)]
  refine ⟨d, d0, fun k hk m t => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m+1)*(d+d) = (k + m*(d+d)) + d + d by rw [Nat.add_mul]; omega, S_add, S_add, tail _ (by omega), ih]
    cases S (two c) k t <;> cases Tail (two c) (k + m*(d+d)) d t <;> rfl

/-- **The rules of a repeating center hold from level `v` on**, where `2^v` is the largest power of two in the period. -/
theorem settle {P : Nat} {c : Int → Bool} {k1 v o : Nat} (w : Word P c k1) (hP : P = 2^v*o) (odd : o % 2 = 1) : Word P c v := by
  obtain ⟨d, d0, h⟩ := level P w.per hP odd
  have big : ∀ k, k1 ≤ k + k1*(d+d) := fun k => by
    have := Nat.le_mul_of_pos_right k1 (show 0 < d+d by omega); omega
  refine ⟨w.pos, w.per, fun k a hk b => ?_, fun k a hk b b' r => ?_⟩
  · rw [← h k hk k1]; exact w.black _ a (big k) b
  · rw [← h k hk k1] at r ⊢; exact w.mono _ a (big k) b b' r

/-! ### A quiet row, and the count of the copies -/

/-- the `2a+1` cells near the end `e` of a run of pairs at which a supporting pair can stand, up to the shift of the row -/
def loc (a : Nat) (e : Int) (i : Nat) : Int := if i < a then e + 1 - 2^i else if i < 2*a then e + 2 - 2^(i-a) else e + 2

/-- two pairs at places that differ by a multiple of `2^a` stand in the same row modulo `p` -/
theorem pair_row (g : SignedOff p N) (d : Word (2^a*N) c a) {x y : Int}
    (hx : two c x = true) (hy : two c y = true) {w : Int} (h : x - y = ((2^a : Nat):Int)*w) : (p:Int) ∣ w := by
  refine Classical.byContradiction fun n => ?_
  have pw : ∀ j, (2:Int)^(a+j) = ((2^a : Nat):Int)*2^j := fun j => by rw [Int.pow_add, Int.natCast_pow]; rfl
  obtain ⟨j, ⟨q, hq⟩ | ⟨q, hq⟩⟩ := g w n
  · have := avoid d (k := a+j) (by omega) (two_black hx)
    rw [pw, show x - ((2^a : Nat):Int)*2^j = y + ((2^a*N : Nat):Int)*q by
      rw [Int.natCast_mul, Int.mul_assoc, ← hq, Int.mul_sub]; omega, two_per d.per, hy] at this
    cases this
  · have := avoid d (k := a+j) (by omega) (two_black hy)
    rw [pw, show y - ((2^a : Nat):Int)*2^j = x + ((2^a*N : Nat):Int)*(-q) by
      rw [Int.mul_neg, Int.natCast_mul, Int.mul_assoc, ← hq, Int.mul_add]; omega, two_per d.per, hx] at this
    cases this

theorem S_split (f : Int → Bool) (x : Int) (a m : Nat) :
    S f (a+m) x = xor (S f a x) (decide (sum (fun i => if f (x - 2^(a+i)) = true then 1 else 0) m % 2 = 1)) := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    rw [← Nat.add_assoc, S, ih, sum]
    generalize sum _ m = s
    cases f (x - 2^(a+m)) with
    | false => simp
    | true =>
      rcases Nat.mod_two_eq_zero_or_one s with h | h
      · have h2 : (s+1) % 2 = 1 := by omega
        simp [h, h2]
      · have h2 : (s+1) % 2 = 0 := by omega
        simp [h, h2]

section
variable {q E : Nat}

/-- **A quiet level.** In every class of rows some row hears nothing from far: at the place `t + 2^k` the sum over all delays below `2^k` is the sum over the near ones. -/
theorem quiet (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (d : Word (2^a*p^(E+1)) c a) (t : Int) {J : Nat} (hJ : a ≤ J) :
    ∃ k, a ≤ k ∧ k % q = J % q ∧ S (two c) k (t + 2^k) = S (two c) a (t + 2^k) := by
  refine Classical.byContradiction fun no => ?_
  have on : p^(E+1) % 2 = 1 := by rw [Nat.pow_mod, odd]; simp
  have on' : p^E % 2 = 1 := by rw [Nat.pow_mod, odd]; simp
  have n0 : 0 < p^E := Nat.pow_pos (by omega)
  have gN := signed_lift b odd p1 g E (Nat.le_refl E)
  have q0 := b.pos
  let j := (J - a) % q
  have jq : j < q := Nat.mod_lt _ q0
  have cls : ∀ s, (a + j + q*s) % q = J % q := fun s => by
    have e1 := Nat.div_add_mod (J-a) q
    rw [Nat.add_mul_mod_self_left, ← Nat.add_mul_mod_self_left (a+j) q ((J-a)/q)]; congr 1
    show a + (J-a) % q + _ = J; omega
  -- `h s i = 1`: the row at level `a + j + q s` hears a pair at the delay `2^(a+i)`
  let h : Nat → Nat → Nat := fun s i => if two c (t + 2^(a+j+q*s) - 2^(a+i)) = true then 1 else 0
  have far : ∀ s, sum (h s) (j + q*s) % 2 = 1 := fun s => by
    refine Classical.byContradiction fun c' => no ⟨a+j+q*s, by omega, cls s, ?_⟩
    have := S_split (two c) (t + 2^(a+j+q*s)) a (j+q*s)
    rw [← Nat.add_assoc] at this
    rw [this]
    show xor _ (decide (sum (h s) (j+q*s) % 2 = 1)) = _
    simp [c']
  obtain ⟨i0, i0j, h0⟩ : ∃ i0, i0 < j ∧ h 0 i0 ≠ 0 := by
    refine Classical.byContradiction fun c' => ?_
    have := far 0
    rw [Nat.mul_zero, Nat.add_zero, sum_ext (g := fun _ => 0 * 0) (fun i hi => Classical.byContradiction fun ne => c' ⟨i, hi, ne⟩), sum_mul] at this
    simp at this
  have true_of : ∀ s i, h s i ≠ 0 → two c (t + 2^(a+j+q*s) - 2^(a+i)) = true := fun s i ne => by
    cases v : two c (t + 2^(a+j+q*s) - 2^(a+i)) with
    | true => rfl
    | false => exact (ne (by show (if _ then 1 else 0) = 0; rw [v]; rfl)).elim
  have pw : ∀ i, (2:Int)^(a+i) = ((2^a : Nat):Int)*2^i := fun i => by rw [Int.pow_add, Int.natCast_pow]; rfl
  -- all far pairs that are heard stand in one class
  have one : ∀ s i, h s i ≠ 0 → i % q = i0 % q := fun s i ne => by
    have dv := pair_row gN d (true_of 0 i0 h0) (true_of s i ne) (w := 2^j - 2^i0 - (2^(j+q*s) - 2^i)) (by
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_assoc a j, pw, pw, pw, pw, Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega)
    have := Int.dvd_add dv (b.shift j s)
    rw [show (2:Int)^j - 2^i0 - (2^(j+q*s) - 2^i) + (2^(j+q*s) - 2^j) = 2^i - 2^i0 by omega] at this
    exact b.same odd p1 this
  let U : Nat → Nat → Nat := fun s r => h s (i0 + q*r)
  let v : Int → Nat := fun y => if two c (t + ((2^a : Nat):Int)*y) = true then 1 else 0
  have vper : ∀ y w : Int, v (y + ((p*p^E : Nat):Int)*w) = v y := fun y w => by
    show (if _ then 1 else 0) = _
    rw [show t + ((2^a : Nat):Int)*(y + ((p*p^E : Nat):Int)*w) = t + ((2^a : Nat):Int)*y + ((2^a*p^(E+1) : Nat):Int)*w by
      rw [Int.mul_add, ← Int.mul_assoc, ← Int.natCast_mul, Nat.pow_succ p E, Nat.mul_comm p]; omega, two_per d.per]
  have Uv : ∀ s r, U s r = v (2^(j+q*s) - 2^(i0+q*r)) := fun s r => by
    show (if _ then 1 else 0) = (if _ then 1 else 0)
    rw [Nat.add_assoc a j, pw, pw, Int.mul_sub, ← Int.add_sub_assoc]
  have eN : p*p^E = p^(E+1) := by rw [Nat.pow_succ, Nat.mul_comm]
  let T := sum (fun m => v (2^j - 2^i0 + p*(m:Int))) (p^E)
  -- `2^(i + q p^E)` is `2^i` modulo `p^(E+1)`
  have round : ∀ i, ∃ w : Int, (2:Int)^(i+q*p^E) = 2^i + ((p*p^E : Nat):Int)*w := fun i => by
    obtain ⟨u, hu, _⟩ := b.exact odd E
    refine ⟨((2^i*u : Nat):Int), ?_⟩
    have := congrArg (Nat.cast (R := Int)) (show 2^(i+q*p^E) = 2^i + p*p^E*(2^i*u) by rw [Nat.pow_add, hu, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, eN])
    rw [Int.natCast_add, Int.natCast_mul (p*p^E), Int.natCast_pow, Int.natCast_pow] at this; exact this
  have per : ∀ s r, U s (r+p^E) = U s r := fun s r => by
    obtain ⟨w, hw⟩ := round (i0+q*r)
    rw [Uv, Uv, Nat.mul_add, ← Nat.add_assoc, hw, ← vper (2^(j+q*s) - (2^(i0+q*r) + ((p*p^E : Nat):Int)*w)) w]
    congr 1; omega
  have cl2 : ∀ s r, ∃ m : Int, (2:Int)^(j+q*s) - 2^(i0+q*r) = 2^j - 2^i0 + p*m := fun s r => by
    obtain ⟨m, hm⟩ := b.shift j s; obtain ⟨m', hm'⟩ := b.shift i0 r
    exact ⟨m - m', by rw [Int.mul_sub]; omega⟩
  have row : ∀ s, sum (U s) (p^E) = T := fun s => by
    rw [sum_congr (Uv s)]
    refine class_sum n0 vper (cl2 s) fun r hr r' hr' dv => (b.inj odd p1 g i0 hr' hr ?_).symm
    rw [eN] at dv
    rwa [show (2:Int)^(j+q*s) - 2^(i0+q*r) - (2^(j+q*s) - 2^(i0+q*r')) = 2^(i0+q*r') - 2^(i0+q*r) by omega] at dv
  have column : ∀ r, sum (fun s => U s r) (p^E) = T := fun r => by
    rw [sum_congr (fun s => Uv s r)]
    refine class_sum n0 vper (fun s => cl2 s r) fun s hs s' hs' dv => b.inj odd p1 g j hs hs' ?_
    rw [eN] at dv
    rwa [show (2:Int)^(j+q*s) - 2^(i0+q*r) - (2^(j+q*s') - 2^(i0+q*r)) = 2^(j+q*s) - 2^(j+q*s') by omega] at dv
  have diag : ∀ l, sum (fun s => U s (s+l)) (p^E) = T := fun l => by
    rw [sum_congr (fun s => Uv s (s+l))]
    refine class_sum n0 vper (fun s => cl2 s (s+l)) fun s hs s' hs' dv => b.inj odd p1 g 0 hs hs' ?_
    rw [eN] at dv
    -- the common factor `2^j - 2^(i0 + q l)` is plus or minus a power of two
    have nd : ¬ (p:Int) ∣ 2^j - 2^(i0+q*l) := fun c' => by
      have := b.same odd p1 c'
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt jq, Nat.mod_eq_of_lt (by omega)] at this; omega
    have fac : ∀ s, (2:Int)^(j+q*s) - 2^(i0+q*(s+l)) = 2^(0+q*s) * (2^j - 2^(i0+q*l)) := fun s => by
      rw [Int.mul_sub, ← Int.pow_add, ← Int.pow_add, show 0+q*s+j = j+q*s by omega, show 0+q*s+(i0+q*l) = i0+q*(s+l) by rw [Nat.mul_add]; omega]
    rw [fac, fac, ← Int.sub_mul] at dv
    have fin : ∀ m, ((p^(E+1) : Nat):Int) ∣ ((2:Int)^(0+q*s) - 2^(0+q*s')) * 2^m → ((p^(E+1) : Nat):Int) ∣ (2:Int)^(0+q*s) - 2^(0+q*s') := fun m h => by
      have h := Int.ofNat_dvd_left.1 h
      rw [Int.natAbs_mul, show ((2:Int)^m).natAbs = 2^m by rw [Int.natAbs_pow]; rfl] at h
      exact Int.ofNat_dvd_left.2 ((Nat.Coprime.pow_left _ (coprime_two_pow odd m)).dvd_of_dvd_mul_right h)
    obtain ⟨m, hm | hm⟩ := gN _ nd
    · apply fin m
      have := Int.dvd_sub dv (Int.dvd_trans hm (Int.dvd_mul_left ((2:Int)^(0+q*s) - 2^(0+q*s')) _))
      rwa [← Int.mul_sub, show (2:Int)^j - 2^(i0+q*l) - (2^j - 2^(i0+q*l) - 2^m) = 2^m by omega] at this
    · apply fin m
      have := Int.dvd_sub (Int.dvd_trans hm (Int.dvd_mul_left ((2:Int)^(0+q*s) - 2^(0+q*s')) _)) dv
      rwa [← Int.mul_sub, show (2:Int)^j - 2^(i0+q*l) + 2^m - (2^j - 2^(i0+q*l)) = 2^m by omega] at this
  have F : ∀ s, sum (h s) (j + q*s) = sum (U s) (s+1) := fun s => sum_blocks i0j (by omega) (one s) s
  -- one round later the whole class is heard once more, so the class is even
  have even : T % 2 = 0 := by
    have f1 := far (p^E)
    have u0 : ∀ r, U (p^E) r = U 0 r := fun r => by
      obtain ⟨w, hw⟩ := round j
      rw [Uv, Uv, hw, Nat.mul_zero, Nat.add_zero, ← vper (2^j - 2^(i0+q*r)) w]; congr 1; omega
    rw [F, sum, row, u0, ← Nat.zero_add (p^E), per] at f1
    have : U 0 0 = 1 := by
      show (if _ then 1 else 0) = 1
      rw [ite_eq_left (by simpa using true_of 0 i0 h0)]
    omega
  have low := triangle on' even per row column diag
  have := sum_odd (f := fun s => sum (U s) (s+1)) (n := p^E) fun s _ => by rw [← F]; exact far s
  omega

/-- in every class of rows some row has a supporting pair at one of the cells `loc a e i` -/
theorem row_near (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (d : Word (2^a*p^(E+1)) c a) {e : Int} (h : two c e = true)
    (h' : two c (e+1) = false) {J : Nat} (hJ : a ≤ J) : ∃ k, a ≤ k ∧ k % q = J % q ∧ ∃ i, i < 2*a+1 ∧ two c (loc a e i + 2^k) = true := by
  obtain ⟨k, hk, ck, qu⟩ := quiet b odd p1 g d (e+1) hJ
  refine ⟨k, hk, ck, ?_⟩
  rcases support d hk h h' with s | ⟨bl, s⟩ | s
  · rw [qu] at s
    obtain ⟨i, l, hi⟩ := S_true s
    exact ⟨i, by omega, by unfold loc; rw [ite_eq_left l, ← hi]; congr 1; omega⟩
  · rw [d.black k _ hk bl, ← d.black a _ (Nat.le_refl a) bl] at s
    obtain ⟨i, l, hi⟩ := S_true s
    exact ⟨a+i, by omega, by unfold loc; rw [ite_eq_right (by omega), ite_eq_left (by omega), ← hi, show a + i - a = i by omega]; congr 1; omega⟩
  · exact ⟨2*a, by omega, by unfold loc; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact s⟩

/-- **Too many rows.** The rows `0` and `2^0, …, 2^(q-1)` have different supporting places among the `2a + 1` cells `loc a e i`. -/
theorem few_classes (b : Base p q E) (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p) (d : Word (2^a*p^(E+1)) c a) {t : Int} (bt : c t = true) : q ≤ 2*a := by
  have gN := signed_lift b odd p1 g E (Nat.le_refl E)
  obtain ⟨e, h, h'⟩ := last_pair d bt
  have nd : ∀ n : Nat, ¬ (p:Int) ∣ 2^n := not_dvd_pow odd p1
  have pick : ∀ m : Nat, ∃ i, ∃ s : Int, m < q+1 → i < 2*a+1 ∧ (m = q ∧ s = 0 ∨ ∃ n : Nat, s = 2^n ∧ n % q = m) ∧
      two c (loc a e i + ((2^a : Nat):Int)*s) = true := fun m => by
    by_cases hm : m < q
    · obtain ⟨k, hk, ck, i, i1, i2⟩ := row_near b odd p1 g d h h' (J := a+m) (by omega)
      have pw : (2:Int)^k = ((2^a : Nat):Int)*2^(k-a) := by
        rw [Int.natCast_pow]; show _ = (2:Int)^a * _; rw [← Int.pow_add]; congr 1; omega
      refine ⟨i, 2^(k-a), fun _ => ⟨i1, Or.inr ⟨k-a, rfl, ?_⟩, by rw [← pw]; exact i2⟩⟩
      -- `k = a + m` modulo `q`, so `k - a = m` modulo `q`
      have dv : (p:Int) ∣ (2:Int)^k - 2^(a+m) := by
        have s1 := b.shift (k%q) (k/q); have s2 := b.shift ((a+m)%q) ((a+m)/q)
        rw [Nat.mod_add_div] at s1 s2; rw [← ck] at s2
        have := Int.dvd_sub s1 s2
        rwa [show (2:Int)^k - 2^(k%q) - (2^(a+m) - 2^(k%q)) = 2^k - 2^(a+m) by omega] at this
      rw [pw, show (2:Int)^(a+m) = ((2^a : Nat):Int)*2^m by rw [Int.pow_add, Int.natCast_pow]; rfl, ← Int.mul_sub] at dv
      rw [b.same odd p1 (dvd_row odd dv), Nat.mod_eq_of_lt hm]
    · by_cases mq : m = q
      · have b1 := two_next h
        have w : c (e+1+1) = false := by unfold two at h'; rw [b1] at h'; exact h'
        have s := d.black a _ (Nat.le_refl _) b1
        rw [w] at s
        obtain ⟨i, l, hi⟩ := S_true s
        exact ⟨i, 0, fun _ => ⟨by omega, Or.inl ⟨mq, rfl⟩, by unfold loc; rw [ite_eq_left l, Int.mul_zero, Int.add_zero]; exact hi⟩⟩
      · exact ⟨0, 0, fun c' => by omega⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
  have inj : ∀ m, m ∈ List.range (q+1) → ∀ l, l ∈ List.range (q+1) → f m = f l → m = l := by
    intro m hm l hl eq
    obtain ⟨s, hs⟩ := hf m; obtain ⟨r, hr⟩ := hf l
    obtain ⟨_, s1, s2⟩ := hs (List.mem_range.1 hm); obtain ⟨_, r1, r2⟩ := hr (List.mem_range.1 hl)
    rw [eq] at s2
    have dv := pair_row gN d s2 r2 (w := s - r) (by rw [Int.mul_sub]; omega)
    rcases s1 with ⟨rfl, rfl⟩ | ⟨n, rfl, hn⟩ <;> rcases r1 with ⟨rfl, rfl⟩ | ⟨n', rfl, hn'⟩
    · rfl
    · exact (nd n' (by have := Int.dvd_neg.2 dv; simpa using this)).elim
    · exact (nd n (by simpa using dv)).elim
    · rw [← hn, ← hn']; exact b.same odd p1 dv
  have nodup := nodup_map_of_inj f List.nodup_range inj
  have := nodup.length_le_of_subset (l₂ := List.range (2*a+1)) fun y hy => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
    obtain ⟨s, hs⟩ := hf m
    exact List.mem_range.2 (hs (List.mem_range.1 hm)).1
  simp only [List.length_map, List.length_range] at this
  omega
end

/-! ### The word of a repeating center of the machine -/

variable {T : Nat}

theorem word_exists (hP : 0 < P) (hc : ∀ t, T ≤ t → x (t+P) 0 = x t 0) :
    ∃ c : Int → Bool, (∀ a, c (a+P) = c a) ∧ ∀ t : Int, (T:Int) ≤ t → col x 0 t = c t := by
  obtain ⟨c, h1, h2⟩ := Rule30NinetyWest.exists_word hP hc
  refine ⟨c, h1, fun t ht => ?_⟩
  rw [col_eq (by omega), h2 _ (by omega)]; congr 1; omega

/-- a tick in the window of level `k+1` for every cell of the word -/
theorem window (hP : 0 < P) {k : Nat} (hk : T + P + 2 ≤ k) (a : Int) : ∃ t q : Int, 2^k + T ≤ t ∧ t + 1 < 2^(k+1) ∧ t = a + P*q := by
  have h0 : ((k:Nat):Int) < 2^k := by have := @Nat.lt_two_pow_self k; rw [← Int.ofNat_lt, Int.natCast_pow] at this; exact this
  have p : (2:Int)^(k+1) = 2*2^k := by rw [Int.pow_succ]; omega
  have h1 := Int.emod_nonneg (a - (2^k + T)) (show (P:Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (a - (2^k + T)) (show (0:Int) < P by omega)
  have h3 := Int.mul_ediv_add_emod (a - (2^k + T)) P
  refine ⟨2^k + T + (a - (2^k + T)) % P, -((a - (2^k + T)) / P), by omega, by omega, ?_⟩
  rw [Int.mul_neg]; omega

theorem left_word (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (h : ∀ t : Int, (T:Int) ≤ t → col x 0 t = c t) {k : Nat} {t : Int}
    (h1 : 2^k + T ≤ t) (h2 : t < 2^(k+1)) : col x (-1) t = S (two c) (k+1) t := by
  rw [pair_echo m white (k+1) t h2]
  refine S_congr fun i hi => ?_
  have : (2:Int)^i ≤ 2^k := by exact_mod_cast Nat.pow_le_pow_right (by decide) (show i ≤ k by omega)
  unfold two; rw [h _ (by omega), h _ (by omega)]

theorem zero' (m : Three x) {t : Int} (h : 0 ≤ t) : col x 0 (t+1) = xor (col x (-1) t) (col x 0 t || col x 1 t) := by
  rw [col_succ h, col_eq h, col_eq h, col_eq h, m.zero]
theorem one' (m : Three x) {t : Int} (h : 0 ≤ t) (w : col x 0 t = false) (b : col x 1 t = true) : col x 1 (t+1) = true := by
  rw [col_eq h] at w b; rw [col_succ h, m.one, w, b]; rfl

theorem word (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (hP : 0 < P) (per : ∀ a, c (a+P) = c a)
    (h : ∀ t : Int, (T:Int) ≤ t → col x 0 t = c t) : Word P c (T+P+3) where
  pos := hP
  per := per
  black k a hk b := by
    obtain ⟨k, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    obtain ⟨t, q, h1, h2, e⟩ := window (T := T) hP (k := k) (by omega) a
    have pos : (0:Int) < 2^k := Int.pow_pos (by decide)
    have z := zero' m (t := t) (by omega)
    rw [left_word m white h h1 (by omega), h t (by omega), h (t+1) (by omega), e, S_per per, show a + P*q + 1 = a + 1 + P*q by omega,
      per_mul per, per_mul per, b] at z
    rw [z]; cases S (two c) (k+1) a <;> rfl
  mono k a hk w w' r := by
    obtain ⟨k, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    obtain ⟨t, q, h1, h2, e⟩ := window (T := T) hP (k := k) (by omega) a
    have pos : (0:Int) < 2^k := Int.pow_pos (by decide)
    have e1 : a + P*q + 1 = a + 1 + P*q := by omega
    have e2 : a + 1 + P*q + 1 = a + 1 + 1 + P*q := by omega
    have z := zero' m (t := t) (by omega)
    have z' := zero' m (t := t+1) (by omega)
    have o := one' m (t := t) (by omega) (by rw [h t (by omega), e, per_mul per]; exact w)
    rw [left_word m white h h1 (by omega), h t (by omega), h (t+1) (by omega), e, S_per per, e1, per_mul per, per_mul per, w] at z
    rw [left_word m white h (by omega) h2, h _ (by omega), h _ (by omega), e, e1, S_per per, e2, per_mul per, per_mul per, w'] at z'
    rw [e, e1] at o
    revert z z' o r
    cases S (two c) (k+1) a <;> cases c (a+1) <;> cases S (two c) (k+1) (a+1) <;> cases c (a+1+1) <;> cases col x 1 (a + P*q) <;>
      cases col x 1 (a + 1 + P*q) <;> simp

/-- the center cannot turn white for ever after a black tick -/
theorem not_dying (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (z : ∀ t : Int, (T:Int) ≤ t → col x 0 t = false) (t : Nat) :
    x t 0 = false := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨n, hn, before⟩ := first (fun t => x t 0) ⟨t, by simpa using no⟩
  have hn' : col x 0 n = true := by rw [col_nat]; exact hn
  have before' : ∀ t : Int, t < n → col x 0 t = false := fun t ht => by
    by_cases c : t < 0
    · exact col_neg c
    · rw [col_eq (by omega)]; exact before _ (by omega)
  have small : ∀ k : Nat, ((k:Nat):Int) < 2^k := fun k => by have := @Nat.lt_two_pow_self k; rw [← Int.ofNat_lt, Int.natCast_pow] at this; exact this
  have q : two (col x 0) n = true := by
    have l := pair_echo m white n n (small n)
    rw [S_false fun i _ => by
      have : (0:Int) < 2^i := Int.pow_pos (by decide)
      unfold two; rw [before' _ (by omega)]; rfl] at l
    unfold two; rw [zero' m (by omega), l, hn']; rfl
  have nT : (n:Int) < T := by
    refine Classical.byContradiction fun c => ?_
    rw [z _ (by omega)] at hn'; cases hn'
  have zq : ∀ t : Int, (T:Int) ≤ t → two (col x 0) t = false := fun t ht => by unfold two; rw [z t ht]; rfl
  -- a large level
  obtain ⟨k, hk⟩ : ∃ k, k = 2*T + 5 := ⟨_, rfl⟩
  have big := small k
  have big' := small (k+1)
  have p : (2:Int)^(k+1+1) = 2^(k+1) + 2^(k+1) := by rw [Int.pow_succ]; omega
  have p0 : (2:Int)^(k+1) = 2^k + 2^k := by rw [Int.pow_succ]; omega
  have rest : ∀ t : Int, 2^(k+1) ≤ t → t < 2^(k+1+1) → col x (-1) t = two (col x 0) (t - 2^(k+1)) := by
    intro t h1 h2
    rw [pair_echo m white (k+1+1) t h2, S, S_false fun i hi => zq _ (by
      have : (2:Int)^i ≤ 2^k := by exact_mod_cast Nat.pow_le_pow_right (by decide) (show i ≤ k by omega)
      omega), Bool.false_xor]
  have r0 : col x 1 (n + 2^(k+1)) = true := by
    have a := rest (n + 2^(k+1)) (by omega) (by omega)
    rw [show (n:Int) + 2^(k+1) - 2^(k+1) = n by omega, q] at a
    have b := zero' m (t := n + 2^(k+1)) (by omega)
    rw [a, z _ (by omega), z _ (by omega)] at b; revert b; cases col x 1 (n + 2^(k+1)) <;> simp
  have r1 : ∀ i : Nat, col x 1 (n + 2^(k+1) + i) = true := by
    intro i; induction i with
    | zero => simpa using r0
    | succ i ih => have := one' m (t := n + 2^(k+1) + i) (by omega) (z _ (by omega)) ih
                   rw [← this]; congr 1
  have e := r1 (T - n)
  rw [show (n:Int) + 2^(k+1) + ((T - n : Nat):Int) = T + 2^(k+1) by omega] at e
  have a := rest (T + 2^(k+1)) (by omega) (by omega)
  rw [show (T:Int) + 2^(k+1) - 2^(k+1) = T by omega, zq _ (Int.le_refl _)] at a
  have b := zero' m (t := T + 2^(k+1)) (by omega)
  rw [a, z _ (by omega), z _ (by omega), e] at b; cases b

/-! ### Odd periods and powers of two -/

/-- **A pair excludes black `2^a` steps later.** Here the period is `2^a N` with `N` odd. -/
theorem pair_then_white {N a : Nat} (odd : N % 2 = 1) (d : Word (2^a*N) c k1) {t : Int} (h : two c t = true) : c (t + 2^a) = false := by
  obtain ⟨j, hj, q, e⟩ := pow_one odd k1
  cases b : c (t + 2^a) with
  | false => rfl
  | true =>
    have := avoid d (k := a + j) (by omega) b
    have e' : (2:Int)^(a+j) = 2^a + ((2^a*N : Nat):Int)*(q:Int) := by
      have := congrArg (fun z : Nat => ((2^a*z : Nat):Int)) e
      simp only [← Nat.pow_add] at this
      rw [Int.natCast_pow] at this
      rw [show (2:Int) = ((2:Nat):Int) from rfl, this, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [show t + 2^a - 2^(a+j) = t + ((2^a*N : Nat):Int)*(-(q:Int)) by rw [e', Int.mul_neg]; omega, two_per d.per, h] at this
    cases this

/-- From a period of the center to a word. -/
theorem white_of_words (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {P : Nat} (hP : 0 < P)
    (no : ∀ (c : Int → Bool) (k : Nat), Word P c k → ∀ s, c s = false)
    (hc : ∃ T, ∀ t, T ≤ t → x (t + P) 0 = x t 0) (t : Nat) : x t 0 = false := by
  obtain ⟨T, hc⟩ := hc
  obtain ⟨c, per, h⟩ := word_exists hP hc
  have d := word m white hP per h
  exact not_dying m white (T := T) (fun s hs => by rw [h s hs]; exact no c _ d s) t

/-- **Many copies are impossible at every length.** Rule 90 left of `-1`, Rule 30 at `-1`, `0`, `1`, anything from cell `2` on, white left half.
Let `p > 1` be odd, let every number that `p` does not divide be a power of two or minus a power of two modulo `p`, and let none of `2^1, …, 2^(2a)` be `1`
modulo `p`. Then the center has no period `2^a p` from some step on, unless it is white at every step. The same holds for every period `2^a p^(e+1)`, if some
power of two is `1` modulo `p` but not modulo `p^2`. -/
theorem no_period_pow (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {p a e : Nat} (odd : p % 2 = 1) (p1 : 1 < p) (g : Signed p)
    (many : ∀ i, 0 < i → i ≤ 2*a → 2^i % p ≠ 1) (w : e = 0 ∨ ∃ i, 2^i % p = 1 ∧ 2^i % p^2 ≠ 1)
    (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*p^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  white_of_words m white (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))) (fun c k d s => by
    cases bs : c s with
    | false => rfl
    | true =>
      obtain ⟨q, b⟩ := base odd p1 w
      have le := few_classes b odd p1 g (settle d rfl (by rw [Nat.pow_mod, odd]; simp)) bs
      obtain ⟨u, hu, _⟩ := b.one
      exact (many q b.pos le (by rw [hu, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p1])).elim) hc

/-- **No odd period.** Rule 90 left of `-1`, rule 30 at `-1`, `0`, `1`, anything from cell `2` on, white left half. If the center has
an odd period from some step on, it is white at every step. -/
theorem no_odd_period (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {P : Nat} (odd : P % 2 = 1)
    (hc : ∃ T, ∀ t, T ≤ t → x (t + P) 0 = x t 0) : ∀ t, x t 0 = false :=
  white_of_words m white (by omega) (fun c k d s => by
    cases b : c s with
    | false => rfl
    | true =>
      obtain ⟨e, h, _⟩ := last_pair d b
      have w := pair_then_white (a := 0) odd (by simpa using d) h
      have := two_next h
      rw [show e + 2^0 = e + 1 by rfl, this] at w; cases w) hc

/-- **No power of two.** In the same machine the center has no period `2^a` from some step on, unless it is white at every step. -/
theorem no_power_of_two (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {a : Nat}
    (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a) 0 = x t 0) : ∀ t, x t 0 = false :=
  white_of_words m white (Nat.pow_pos (by decide)) (fun c k d s => by
    cases b : c s with
    | false => rfl
    | true =>
      obtain ⟨e, h, _⟩ := last_pair d b
      have w := pair_then_white (N := 1) (a := a) rfl (by simpa using d) h
      have p := d.per e
      rw [Int.natCast_pow] at p
      rw [show e + 2^a = e + ((2:Nat):Int)^a from rfl, p, two_black h] at w; cases w) hc

theorem evol_const (b : Bool) (t : Nat) : evol (fun _ => b) (t+1) = fun _ => false := by
  induction t with
  | zero => funext p; show rule b b b = false; cases b <;> rfl
  | succ t ih => funext p; show rule _ _ _ = false; rw [ih]; rfl

/-! ### Quiet, burst, quiet -/

/-- cells `0, 1, 2, …` follow Rule 30; nothing is assumed about the cells left of `0` -/
def East (z : Nat → Int → Bool) : Prop := ∀ t p, 0 ≤ p → z (t+1) p = rule (z t (p-1)) (z t p) (z t (p+1))

variable {z : Nat → Int → Bool}

/-- cell `0` and its left neighbor are white for `q` ticks from tick `s` on -/
def Quiet (z : Nat → Int → Bool) (s q : Nat) : Prop := ∀ i, i < q → z (s+i) 0 = false ∧ z (s+i) (-1) = false

theorem cone (e : East z) {s q : Nat} (h : Quiet z s q) (j : Nat) : ∀ i, i + j < q → z (s+i) j = false ∧ z (s+i) ((j:Int)-1) = false := by
  induction j with
  | zero => intro i hi; exact h i (by omega)
  | succ j ih =>
    intro i hi
    have a := ih i (by omega); have b := ih (i+1) (by omega)
    have r := e (s+i) j (by omega)
    rw [show s + i + 1 = s + (i+1) by omega, b.1, a.1, a.2] at r
    refine ⟨?_, by rw [show ((j+1:Nat):Int) - 1 = j by omega]; exact a.1⟩
    rw [Int.natCast_succ]; revert r; unfold rule; cases z (s+i) ((j:Int)+1) <;> simp

/-- the last tick before a quiet is black in many cells -/
theorem black_before (e : East z) {n q : Nat} (h : Quiet z (n+1) q) (act : z n 0 = true ∨ z n (-1) = true) (j : Nat) (hj : j + 1 < q) : z n j = true := by
  have inv : ∀ i : Nat, i < q → z n ((i:Int)-1) = (z n i || z n (i+1)) := fun i hi => by
    have a := (cone e h i 0 (by omega)).1
    have r := e n i (by omega)
    rw [show n + 1 + 0 = n + 1 from rfl] at a
    rw [a] at r; revert r; unfold rule
    cases z n ((i:Int)-1) <;> cases z n (i:Int) <;> cases z n ((i:Int)+1) <;> simp
  cases c : z n j with
  | true => rfl
  | false =>
    exfalso
    have c' : z n ((j:Int)+1) = false := by
      have := inv (j+1) hj; rw [show ((j+1:Nat):Int) - 1 = j by omega, c] at this
      revert this; rw [Int.natCast_succ]; cases z n ((j:Int)+1) <;> simp
    have down : ∀ k : Nat, k ≤ j → z n ((j-k : Nat):Int) = false ∧ z n (((j-k : Nat):Int)+1) = false := by
      intro k; induction k with
      | zero => intro _; exact ⟨c, c'⟩
      | succ k ih =>
        intro hk; have a := ih (by omega); have b := inv (j-k) (by omega)
        rw [a.1, a.2, show ((j-k : Nat):Int) - 1 = ((j-(k+1) : Nat):Int) by omega] at b
        exact ⟨b, by rw [show ((j-(k+1) : Nat):Int) + 1 = ((j-k : Nat):Int) by omega]; exact a.1⟩
    have z0 := down j (Nat.le_refl _)
    rw [show j - j = 0 by omega] at z0
    have z1 := inv 0 (by omega)
    rw [show ((0:Nat):Int) = 0 from rfl] at z0 z1
    rw [z0.1, z0.2] at z1
    rcases act with a | a
    · rw [z0.1] at a; cases a
    · rw [show (0:Int) - 1 = -1 from rfl, a] at z1; cases z1

/-- the length of quiet that is enough for bursts of at most `w` ticks -/
def Enough (w : Nat) : Nat := 2^(80*w)

/-- **Quiet, burst, quiet is impossible.** Beside Rule 30 on the cells `0, 1, 2, …`, with any start: if cell `0` and its left neighbor are white for
`Enough w` ticks, and again for `Enough w` ticks after `w` more ticks, then they are white in between. -/
theorem quiet_burst_quiet (e : East z) {s w : Nat} (q1 : Quiet z s (Enough w)) (q2 : Quiet z (s + Enough w + w) (Enough w)) :
    Quiet z (s + Enough w) w := by
  refine Classical.byContradiction fun no => ?_
  -- the last tick of the burst
  let act : Nat → Bool := fun i => z (s + Enough w + w - 1 - i) 0 || z (s + Enough w + w - 1 - i) (-1)
  have ex : ∃ i, i < w ∧ act i = true := by
    refine Classical.byContradiction fun c => no fun i hi => ?_
    have : act (w-1-i) = false := by
      cases v : act (w-1-i) with
      | false => rfl
      | true => exact (c ⟨w-1-i, by omega, v⟩).elim
    simp only [act] at this
    rw [show s + Enough w + w - 1 - (w-1-i) = s + Enough w + i by omega] at this
    revert this; cases z (s + Enough w + i) 0 <;> cases z (s + Enough w + i) (-1) <;> simp
  obtain ⟨i0, lt0, h0⟩ := ex
  obtain ⟨k, hk, before⟩ := first act ⟨i0, h0⟩
  have kw : k < w := by
    rcases Nat.lt_or_ge i0 k with c | c
    · rw [before i0 c] at h0; cases h0
    · omega
  obtain ⟨u, hu⟩ : ∃ u, u = w - 1 - k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Enough w := ⟨_, rfl⟩
  rw [← hQ] at q1 q2
  have n_eq : s + Enough w + w - 1 - k = s + Q + u := by omega
  have q2' : Quiet z (s + Q + u + 1) Q := by
    intro i hi
    rcases Nat.lt_or_ge i k with c | c
    · have := before (k-1-i) (by omega); simp only [act] at this
      rw [show s + Enough w + w - 1 - (k-1-i) = s + Q + u + 1 + i by omega] at this
      revert this; cases z (s + Q + u + 1 + i) 0 <;> cases z (s + Q + u + 1 + i) (-1) <;> simp
    · have := q2 (i-k) (by omega); rw [show s + Q + w + (i-k) = s + Q + u + 1 + i by omega] at this; exact this
  have a0 : z (s+Q+u) 0 = true ∨ z (s+Q+u) (-1) = true := by
    simp only [act] at hk; rw [n_eq] at hk; revert hk; cases z (s+Q+u) 0 <;> simp
  have black := black_before e q2' a0
  -- the same cells in a row of the full line
  obtain ⟨x, hx⟩ : ∃ x : Int → Bool, x = fun p => if p < 0 then false else z s p := ⟨_, rfl⟩
  have same : ∀ i, i ≤ Q → (∀ p : Int, p < 0 → evol x i p = false) ∧ ∀ p : Int, 0 ≤ p → evol x i p = z (s+i) p := by
    intro i; induction i with
    | zero => intro _; subst hx; exact ⟨fun p h => ite_eq_left h, fun p h => ite_eq_right (by omega)⟩
    | succ i ih =>
      intro hi; have ih := ih (by omega); have q := q1 i (by omega)
      refine ⟨fun p h => ?_, fun p h => ?_⟩
      · show rule _ _ _ = false
        rw [ih.1 (p-1) (by omega), ih.1 p h]
        have : evol x i (p+1) = false := by
          by_cases c : p + 1 < 0
          · exact ih.1 _ c
          · rw [show p + 1 = 0 by omega, ih.2 0 (by omega)]; exact q.1
        rw [this]; rfl
      · rw [show s + (i+1) = s + i + 1 by omega, e _ _ h]
        show rule _ _ _ = _
        rw [ih.2 p h, ih.2 (p+1) (by omega)]
        by_cases c : p = 0
        · subst c; rw [ih.1 _ (by omega)]; have := q.2; rw [show (0:Int) - 1 = -1 from rfl, this]
        · rw [ih.2 (p-1) (by omega)]
  have same' : ∀ v : Nat, ∀ p : Int, (v:Int) ≤ p → evol x (Q+v) p = z (s+Q+v) p := by
    intro v; induction v with
    | zero => intro p h; exact (same Q (Nat.le_refl _)).2 p (by omega)
    | succ v ih =>
      intro p h
      rw [show s + Q + (v+1) = s + Q + v + 1 by omega, e _ _ (by omega)]
      show rule (evol x (Q+v) (p-1)) (evol x (Q+v) p) (evol x (Q+v) (p+1)) = _
      rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
  -- the kit's theorem on a white run before a black slab, in column `u`
  obtain ⟨y, hy⟩ : ∃ y : Int → Bool, y = fun p => x (p+u) := ⟨_, rfl⟩
  have sh : ∀ i p, evol y i p = evol x i (p+u) := fun i p => (evol_shift_all (x := y) (x' := x) (d := (u:Int)) (fun p => by rw [hy]) i p).symm
  have uQ : u < Q := by
    have : w < 2^w := Nat.lt_two_pow_self
    have : 2^w ≤ 2^(80*w) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hQ]; unfold Enough; omega
  obtain ⟨V, hV⟩ : ∃ V, V = 2^(40*u+16) := ⟨_, rfl⟩
  have V1 : 40*u+16 < V := by rw [hV]; exact Nat.lt_two_pow_self
  have V2 : V*V*4 ≤ Q := by
    rw [hV, ← Nat.pow_add, show (4:Nat) = 2^2 from rfl, ← Nat.pow_add, hQ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have V3 : 2*V ≤ V*V := Nat.mul_le_mul_right V (by omega)
  have age : resetAge (40*u+16) = V - 1 + 2*V*V := by rw [hV]; rfl
  have V4 : 2*V*V = 2*(V*V) := Nat.mul_assoc _ _ _
  have bound := white_run_before_black_slab y 0 (Q-u) (2*u) (Q-2-u) (fun t ht => by
      rw [sh, Nat.zero_add, (same t (by omega)).2 _ (by omega), Int.zero_add]; exact (cone e q1 u t (by omega)).1)
    (fun j h1 h2 => by
      rw [sh, show 0+(Q-u)+2*u = Q+u by omega, same' u _ (by omega)]
      have := black (j+u).toNat (by omega); rw [Int.toNat_of_nonneg (by omega)] at this; exact this)
    (by
      rw [show 20*(2*u)+17 = (40*u+16)+1 by omega, Nat.pow_succ, ← hV]
      exact Nat.max_le.mpr ⟨by omega, by omega⟩)
  rw [show 20*(2*u)+16 = 40*u+16 by omega, age] at bound
  omega

/-! ### Nested repeats -/

/-- Rule 90 left of `-1`, Rule 30 at every cell from `-1` on. -/
structure Full (x : Nat → Int → Bool) : Prop where
  west : ∀ t p, p < -1 → x (t+1) p = xor (x t (p-1)) (x t (p+1))
  east : ∀ t p, -1 ≤ p → x (t+1) p = rule (x t (p-1)) (x t p) (x t (p+1))

theorem Full.three {x : Nat → Int → Bool} (m : Full x) : Three x where
  west := m.west
  left t := m.east t (-1) (by omega)
  zero t := m.east t 0 (by omega)
  one t := m.east t 1 (by omega)

theorem S_one {f : Int → Bool} {t : Int} {i : Nat} (one : f (t - 2^i) = true) : ∀ {k : Nat}, i < k → (∀ j, j < k → j ≠ i → f (t - 2^j) = false) →
    S f k t = true := by
  intro k; induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hi rest
    rw [S]
    by_cases c : i = k
    · subst c; rw [S_false fun j hj => rest j (by omega) (by omega), one]; rfl
    · rw [ih (by omega) fun j hj => rest j (by omega), rest k (by omega) (fun h => c h.symm)]; rfl

theorem window2 {P : Nat} (hP : 0 < P) (b a : Int) : ∃ t q : Int, b ≤ t ∧ t < b + P ∧ t = a + P*q := by
  have h1 := Int.emod_nonneg (a - b) (show (P:Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (a - b) (show (0:Int) < P by omega)
  have h3 := Int.mul_ediv_add_emod (a - b) P
  exact ⟨b + (a - b) % P, -((a - b) / P), by omega, by omega, by rw [Int.mul_neg]; omega⟩

/-- **No nested repeats, at any depth.** Rule 90 left of `-1`, Rule 30 at every cell from `-1` on, white left half, any right half. Suppose the center has
period `2^a * N` from tick `T` on, and from then on its black pairs stand only in the first `w+1` places of the blocks of length `2^a`. If `2^a` is large
compared with `w`, the center is white. Nothing is assumed about `N`. -/
theorem no_nested {x : Nat → Int → Bool} (m : Full x) (white : ∀ p, p < 0 → x 0 p = false) {T N w a g : Nat} (hN : 0 < N)
    (big : 4*(Enough (w+1) + w + 1) ≤ 2^a) (hc : ∀ t, T ≤ t → x (t + 2^a*N) 0 = x t 0)
    (nested : ∀ t, T ≤ t → x t 0 = true → x (t+1) 0 = true → (t+g) % 2^a ≤ w) (t : Nat) : x t 0 = false := by
  obtain ⟨E, hE⟩ : ∃ E, E = Enough (w+1) := ⟨_, rfl⟩
  rw [← hE] at big
  obtain ⟨b, rfl⟩ : ∃ b, a = b+2 := ⟨a-2, by
    rcases Nat.lt_or_ge a 2 with c | c
    · have : 2^a ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · omega⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2^b := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2^(b+2) := ⟨_, rfl⟩
  have MB : M = 4*B := by rw [hM, hB, Nat.pow_succ, Nat.pow_succ]; omega
  rw [← hM] at hc nested big
  have hP : 0 < M*N := Nat.mul_pos (by omega) hN
  have m3 := m.three
  obtain ⟨c, per, h⟩ := word_exists hP hc
  have d := word m3 white hP per h
  refine not_dying m3 white (T := T) (fun s hs => ?_) t
  rw [h s hs]
  cases bs : c s with
  | false => rfl
  | true =>
  exfalso
  -- places of the pairs of the word
  have place : ∀ y : Int, two c y = true → (y + g) % M ≤ w := by
    intro y hy
    obtain ⟨t, q, h1, _, e⟩ := window2 hP T y
    have hy' : two c t = true := by rw [e, two_per per]; exact hy
    have b1 := two_black hy'; have b2 := two_next hy'
    rw [← h t h1, col_eq (by omega)] at b1
    rw [← h (t+1) (by omega), col_succ (by omega)] at b2
    have := nested t.toNat (by omega) b1 b2
    have e2 : (((t.toNat + g) % M : Nat) : Int) = (y + g) % M := by
      rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg (by omega), e, show y + ((M*N : Nat):Int)*q + g = y + g + (M:Int)*(N*q) by
        rw [Int.natCast_mul, Int.mul_assoc]; omega, Int.add_mul_emod_self_left]
    omega
  obtain ⟨e, he, _⟩ := last_pair d bs
  -- a block of length `M` that starts with this pair, in the window of a high level
  obtain ⟨k, hk⟩ : ∃ k, k = T + M*N + 4*M + 3 := ⟨_, rfl⟩
  have kp : ((k:Nat):Int) < 2^k := by have := @Nat.lt_two_pow_self k; rw [← Int.ofNat_lt, Int.natCast_pow] at this; exact this
  have k2 : (2:Int)^(k+1) = 2*2^k := by rw [Int.pow_succ]; omega
  obtain ⟨t1, q, h1, h2, et⟩ := window2 hP (2^k + T + M) e
  have pt : two c t1 = true := by rw [et, two_per per]; exact he
  have pu := place t1 pt
  have pu0 := Int.emod_nonneg (t1 + g) (show (M:Int) ≠ 0 by omega)
  have pd := Int.mul_ediv_add_emod (t1 + g) M
  obtain ⟨u, hu⟩ : ∃ u : Nat, (u:Int) = (t1 + g) % M := ⟨((t1+g) % M).toNat, Int.toNat_of_nonneg pu0⟩
  obtain ⟨t0, ht0⟩ : ∃ t0 : Nat, (t0:Int) = t1 - u := ⟨(t1-u).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨r, hr⟩ : ∃ r : Int, (t0:Int) + g = M*r := ⟨(t1+g)/M, by omega⟩
  -- a pair at `t0 + v` has `v mod M ≤ w`
  have off : ∀ v : Int, w < v % M → two c (t0 + v) = false := by
    intro v hv
    cases p : two c (t0 + v) with
    | false => rfl
    | true =>
      have := place _ p
      rw [show (t0:Int) + v + g = v + M*r by omega, Int.add_mul_emod_self_left] at this; omega
  have small : ∀ v : Int, 0 ≤ v → v < M → v % M = v := fun v a b => Int.emod_eq_of_lt a b
  have up : ∀ v : Int, -M ≤ v → v < 0 → v % M = v + M := fun v a b => by
    rw [← Int.add_mul_emod_self_left v M 1, Int.mul_one]; exact Int.emod_eq_of_lt (by omega) (by omega)
  -- the delays: at least `M`, equal to `2B`, or at most `B`
  have delays : ∀ i : Nat, (∃ j : Int, (2:Int)^i = M*j) ∨ (i = b+1 ∧ (2:Int)^i = 2*B) ∨ ((2:Int)^i ≤ B ∧ (0:Int) < 2^i) := by
    intro i
    rcases Nat.lt_or_ge i (b+2) with c | c
    · right
      by_cases c2 : i = b+1
      · left; exact ⟨c2, by rw [c2, Int.pow_succ, hB, Int.natCast_pow]; show (2:Int)^b*2 = 2*2^b; omega⟩
      · right; refine ⟨?_, Int.pow_pos (by decide)⟩
        rw [hB]; exact_mod_cast Nat.pow_le_pow_right (by decide) (show i ≤ b by omega)
    · left; refine ⟨((2^(i-(b+2)) : Nat):Int), ?_⟩
      rw [hM, ← Int.natCast_mul, ← Nat.pow_add, show b+2+(i-(b+2)) = i by omega, Int.natCast_pow]; rfl
  have big' : E + w + 1 ≤ B := by omega
  -- no pair is heard away from the middle of the block
  have silent : ∀ v : Nat, w < v → v < M → (v < 2*B → 2*B ≤ v + E) →  ∀ i : Nat, (i = b+1 → v < 2*B ∨ 2*B + w < v) → two c ((t0 + v : Nat) - 2^i) = false := by
    intro v v1 v2 v3 i hi
    rw [show ((t0 + v : Nat):Int) - 2^i = t0 + ((v:Int) - 2^i) by omega]
    apply off
    rcases delays i with ⟨j, hj⟩ | ⟨hi', hj⟩ | ⟨hj, hj'⟩
    · rw [hj, show (v:Int) - M*j = v + M*(-j) by rw [Int.mul_neg]; omega, Int.add_mul_emod_self_left, small _ (by omega) (by omega)]; omega
    · rw [hj]
      rcases hi hi' with c | c
      · have := v3 c; rw [up _ (by omega) (by omega)]; omega
      · rw [small _ (by omega) (by omega)]; omega
    · by_cases c : v < 2*B
      · have := v3 c; rw [small _ (by omega) (by omega)]; omega
      · rw [small _ (by omega) (by omega)]; omega
  have left : ∀ v : Nat, v < M → x (t0+v) (-1) = S (two c) (k+1) ((t0+v : Nat):Int) := by
    intro v hv
    rw [← col_nat (x := x)]; exact left_word m3 white h (by omega) (by omega)
  have quiet : ∀ v : Nat, w < v → v < M → (v < 2*B → 2*B ≤ v + E) → (v < 2*B ∨ 2*B + w < v) → x (t0+v) 0 = false ∧ x (t0+v) (-1) = false := by
    intro v v1 v2 v3 v4
    have l0 : S (two c) (k+1) ((t0+v : Nat):Int) = false :=
      S_false fun i _ => silent v v1 v2 v3 i fun _ => v4
    refine ⟨?_, by rw [left v v2]; exact l0⟩
    rw [← col_nat (x := x), h _ (by omega)]
    cases bv : c ((t0+v : Nat):Int) with
    | false => rfl
    | true =>
      have := d.black (k+1) _ (by omega) bv
      rw [l0] at this
      have two1 : two c (t0 + (v:Int)) = true := by
        unfold two; rw [show (t0:Int) + v = ((t0+v : Nat):Int) by omega, bv]; revert this; cases c (((t0+v : Nat):Int)+1) <;> simp
      rw [off v (by rw [small _ (by omega) (by omega)]; omega)] at two1; cases two1
  -- quiet, burst, quiet
  have q1 : Quiet x (t0 + 2*B - E) E := fun i hi => by
    rw [show t0 + 2*B - E + i = t0 + (2*B - E + i) by omega]; exact quiet _ (by omega) (by omega) (by omega) (by omega)
  have q2 : Quiet x (t0 + 2*B - E + E + (w+1)) E := fun i hi => by
    rw [show t0 + 2*B - E + E + (w+1) + i = t0 + (2*B + w + 1 + i) by omega]; exact quiet _ (by omega) (by omega) (by omega) (by omega)
  rw [hE] at q1 q2
  have mid := (quiet_burst_quiet (fun t p hp => m.east t p (by omega)) q1 q2 u (by omega)).2
  rw [← hE, show t0 + 2*B - E + E + u = t0 + (2*B + u) by omega, left _ (by omega)] at mid
  have one : S (two c) (k+1) ((t0 + (2*B+u) : Nat):Int) = true := by
    have bk : b + 1 < k + 1 := by
      have : b < 2^b := Nat.lt_two_pow_self
      omega
    refine S_one (i := b+1) ?_ bk fun j _ hj => silent (2*B+u) (by omega) (by omega) (by omega) j fun c => (hj c).elim
    have : (2:Int)^(b+1) = 2*B := by rw [Int.pow_succ, hB, Int.natCast_pow]; show (2:Int)^b*2 = 2*2^b; omega
    rw [this, show ((t0 + (2*B+u) : Nat):Int) - 2*B = t1 by omega]; exact pt
  rw [one] at mid; cases mid

/-- the size condition in explicit numbers -/
theorem enough_le {w a : Nat} (h : 80*w + 83 ≤ a) : 4*(Enough (w+1) + w + 1) ≤ 2^a := by
  have l : w + 1 < 2^(w+1) := Nat.lt_two_pow_self
  have k : 2^(w+1) ≤ 2^(80*(w+1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have m : 2^(80*(w+1)+3) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at m
  unfold Enough; omega

/-- **No nested repeats, explicit form.** The period is `2^a * N`, for any `N`, and `a` is at least `80 * w + 83`. -/
theorem no_nested_explicit {x : Nat → Int → Bool} (m : Full x) (white : ∀ p, p < 0 → x 0 p = false) {T N w a g : Nat} (hN : 0 < N)
    (big : 80*w + 83 ≤ a) (hc : ∀ t, T ≤ t → x (t + 2^a*N) 0 = x t 0)
    (nested : ∀ t, T ≤ t → x t 0 = true → x (t+1) 0 = true → (t+g) % 2^a ≤ w) (t : Nat) : x t 0 = false :=
  no_nested m white hN (enough_le big) hc nested t

/-- period `3 * 2^1000`, black pairs only in the first twelve places of each block of length `2^1000` -/
example {x : Nat → Int → Bool} (m : Full x) (white : ∀ p, p < 0 → x 0 p = false) (hc : ∀ t, 1000 ≤ t → x (t + 2^1000*3) 0 = x t 0)
    (nested : ∀ t, 1000 ≤ t → x t 0 = true → x (t+1) 0 = true → (t+0) % 2^1000 ≤ 11) (t : Nat) : x t 0 = false :=
  no_nested_explicit m white (w := 11) (by decide) (by decide) hc nested t

/-- period `3 * 2^163`, black pairs only in the first two places of each block of length `2^163` -/
example {x : Nat → Int → Bool} (m : Full x) (white : ∀ p, p < 0 → x 0 p = false) (hc : ∀ t, 1000 ≤ t → x (t + 2^163*3) 0 = x t 0)
    (nested : ∀ t, 1000 ≤ t → x t 0 = true → x (t+1) 0 = true → (t+0) % 2^163 ≤ 1) (t : Nat) : x t 0 = false :=
  no_nested_explicit m white (w := 1) (by decide) (by decide) hc nested t

/-! ### What a repeating center must look like -/

/-- if the center is white at every tick, the first row is white -/
theorem white_start {x : Nat → Int → Bool} (m : Full x) (white : ∀ p, p < 0 → x 0 p = false) (z : ∀ t, x t 0 = false) (p : Int) : x 0 p = false := by
  have l : ∀ t, x t (-1) = false := fun t => by
    have tk : ((t:Nat):Int) < 2^t := by have := @Nat.lt_two_pow_self t; rw [← Int.ofNat_lt, Int.natCast_pow] at this; exact this
    rw [← col_nat (x := x), pair_echo m.three white t t tk]
    refine S_false fun i _ => ?_
    have c : col x 0 ((t:Int) - 2^i) = false := by unfold col; split <;> simp [z]
    unfold two; rw [c]; rfl
  by_cases h : p < 0
  · exact white p h
  · have := (cone (z := x) (s := 0) (q := p.toNat+1) (fun t p hp => m.east t p (by omega)) (fun i _ => ⟨z _, l _⟩) p.toNat 0 (by omega)).1
    rw [Int.toNat_of_nonneg (by omega)] at this; exact this

/-- **A repeating center has few blocks and spread pairs.** Rule 90 left of `-1`, Rule 30 at every cell from `-1` on, a first row that is white left of
`0` and not white everywhere. Suppose the center has period `2^a * N` from tick `T` on. Then
1. for `N = p^(e+1)` with `p` and `e` as in `no_period_pow`, one of `2^1, …, 2^(2a)` is `1` modulo `p`;
2. for every `N`, every way `g` to cut time into blocks of length `2^a`, and every `w` with `80 * w + 83 ≤ a`, some black pair after `T` stands beyond the first
`w + 1` places of its block. -/
theorem repeating_center {x : Nat → Int → Bool} (m : Full x) (white : ∀ p, p < 0 → x 0 p = false) {q : Int} (start : x 0 q = true) {T N a : Nat} (hN : 0 < N)
    (hc : ∀ t, T ≤ t → x (t + 2^a*N) 0 = x t 0) :
    (∀ p e, N = p^(e+1) → p % 2 = 1 → 1 < p → Signed p → (e = 0 ∨ ∃ i, 2^i % p = 1 ∧ 2^i % p^2 ≠ 1) → ∃ i, 0 < i ∧ i ≤ 2*a ∧ 2^i % p = 1) ∧
    ∀ g w, 80*w + 83 ≤ a → ∃ t, T ≤ t ∧ x t 0 = true ∧ x (t+1) 0 = true ∧ w < (t+g) % 2^a := by
  have no : ¬ ∀ t, x t 0 = false := fun z => by rw [white_start m white z q] at start; cases start
  refine ⟨fun p e eN odd p1 g w => ?_, fun g w big => ?_⟩
  · subst eN
    exact Classical.byContradiction fun c => no (no_period_pow m.three white odd p1 g (fun i i0 hi h => c ⟨i, i0, hi, h⟩) w ⟨T, hc⟩)
  · refine Classical.byContradiction fun c => no (no_nested_explicit (g := g) m white hN big hc fun t h1 h2 h3 => ?_)
    exact Nat.le_of_not_lt fun h => c ⟨t, h1, h2, h3, h⟩

/-! ### Concrete machines and examples -/

/-- Rule 90 left of `-1`, Rule 30 at `-1`, `0`, `1`, any rule `g t p` from cell `2` on, any first row `s`. -/
def run (g : Nat → Int → Bool → Bool → Bool → Bool) (s : Int → Bool) : Nat → Int → Bool
  | 0, p => s p
  | t+1, p => if p < -1 then xor (run g s t (p-1)) (run g s t (p+1))
      else if p ≤ 1 then xor (run g s t (p-1)) (run g s t p || run g s t (p+1))
      else g t p (run g s t (p-1)) (run g s t p) (run g s t (p+1))

theorem run_three (g s) : Three (run g s) where
  west t p h := by simp only [run, h, ite_true]
  left t := by simp [run]
  zero t := by simp [run]
  one t := by simp [run]

theorem run_full (s) : Full (run (fun _ _ a b c => rule a b c) s) where
  west t p h := by simp only [run, h, ite_true]
  east t p h := by
    have c : ¬ p < -1 := by omega
    simp only [run, c, ite_false, rule, ite_self]

example {x : Nat → Int → Bool} {a e : Nat} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (ha : a ≤ 8) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*19^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  no_period_pow m white rfl (by decide) (signed_of_check (by decide) (by decide +kernel)) (small_powers ha (by decide +kernel)) (Or.inr ⟨18, by decide, by decide +kernel⟩) hc

example {x : Nat → Int → Bool} {a e : Nat} (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (ha : a ≤ 25) (hc : ∃ T, ∀ t, T ≤ t → x (t + 2^a*103^(e+1)) 0 = x t 0) : ∀ t, x t 0 = false :=
  no_period_pow m white rfl (by decide) (signed_of_check (by decide) (by decide +kernel)) (small_powers ha (by decide +kernel)) (Or.inr ⟨51, by decide +kernel, by decide +kernel⟩) hc

example : (List.range 14).map (fun t => run (fun _ _ a b c => xor a (b || c)) (fun p => p == 0) t 0) = [true, true, false, true, true, true, true, true, false, true, false, false, false, false] := by decide +kernel

end Ruliology.CellularAutomata.Rule30PairEcho
