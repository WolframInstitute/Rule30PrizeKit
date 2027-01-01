module

public import Ruliology.CellularAutomata.Rule30ThreeRepeats

/-!
# One black cell between two Rule 90 half-lines: the center, tick by tick

Rule 30 at the cells `-1`, `0`, `1` and Rule 90 at every other cell (`Rule30ThreeRepeats.mixed`), from a first row with one black cell, at the center. It is not Rule 30, and
nothing here decides Problem 1.

* `center`: the center is black at tick `t` exactly if `t` is odd or `⌊log₂ (t+1)⌋` is even. So it is black at every tick or only at every second tick, and this changes at the
  powers of two.
* `right_neighbor`: the right neighbor is black exactly at the odd ticks.
* `never_repeats`: so the center has no period, from any tick on.
* `right_echo`: beside a Rule 90 right half that is white at the start, cell `2` is the xor of the colors of cell `1` at the delays `1, 3, 7, 15, …`. It is the mirror image of
  the sum over copies in `Rule30PairEcho`.

`Rule30ThreeRepeats` has a first row with infinitely many cells to choose from whose center repeats with period 1536, and leaves the start with one black cell open. This module
settles that start.

**Method.** Both sides are known: the left neighbor is the echo of the pairs of the center (`Rule30PairEcho.pair_echo`), cell `2` is the echo of the right neighbor. With the two
columns as in the formula, both echoes are sums over the numbers `n - 2^i`, where `n` is the odd one of `t+1`, `t+2`. An odd number of these has an even `⌊log₂⌋` (`T_all`).
So the formula goes on from tick to tick (`columns`).

**Limits.** One start only. From many other starts with finitely many black cells, for example one black cell beside the center, the center of this machine looks random
in computer tests, and nothing is proved about them.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MixedOneCell

open Rule30PairEcho
open Rule30ThreeRepeats (mixed lt_pow)

/-- `⌊log₂ n⌋` is even -/
def lam (n : Nat) : Bool := decide (n.log2 % 2 = 0)

/-- the center: black at every odd tick, and at the even ticks `t` with `⌊log₂ (t+1)⌋` even -/
def c (t : Nat) : Bool := decide (t % 2 = 1) || lam (t+1)

theorem lam_eq {m n : Nat} (h : 2^m ≤ n) (h' : n < 2^(m+1)) : lam n = decide (m % 2 = 0) := by
  have p := Nat.two_pow_pos m
  unfold lam; rw [(Nat.log2_eq_iff (by omega)).2 ⟨h, h'⟩]

theorem top (n : Nat) (h : n ≠ 0) : ∃ m, 2^m ≤ n ∧ n < 2^(m+1) := ⟨n.log2, (Nat.log2_eq_iff h).1 rfl⟩

/-- xor of `lam (n - 2^i)` for `1 ≤ i ≤ k`, as long as `n - 2^i ≥ e` -/
def T (n e : Nat) : Nat → Bool
  | 0 => false
  | k+1 => xor (T n e k) (if 2^(k+1) + e ≤ n then lam (n - 2^(k+1)) else false)

/-- The sum before its last term: `n = 2^m + r` has `⌊log₂⌋ = m` for the small steps and `m-1` for the others. -/
theorem T_low {m j r e : Nat} (he : e ≤ 3) (h1 : 2^j ≤ r) (h2 : r < 2^(j+1)) (hr : r % 2 = 1) (hj : j < m) : ∀ k, k + 1 ≤ m →
    T (2^m + r) e k = if k ≤ j then decide (k % 2 = 1 ∧ m % 2 = 0) else xor (decide (j % 2 = 1 ∧ m % 2 = 0)) (decide ((k-j) % 2 = 1 ∧ m % 2 = 1)) := by
  intro k; induction k with
  | zero => intro _; simp [T]
  | succ k ih =>
    intro hk
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m-1, by omega⟩
    have p : 2^(m'+1) = 2*2^m' := by rw [Nat.pow_succ]; omega
    have q1 : 2^(k+1) ≤ 2^m' := Nat.pow_le_pow_right (by decide) (by omega)
    have q0 : 2 ≤ 2^(k+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
    have z : 2^(k+1) + e ≤ 2^(m'+1) + r := by omega
    rw [T, ih (by omega), ite_eq_left z]
    by_cases c : k + 1 ≤ j
    · have q2 : 2^(k+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) c
      have q3 : 2^(j+1) ≤ 2^(m'+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have q4 : 2^(m'+1+1) = 2*2^(m'+1) := by rw [Nat.pow_succ]; omega
      rw [lam_eq (m := m'+1) (by omega) (by omega), ite_eq_left c, ite_eq_left (show k ≤ j by omega)]
      rcases Nat.mod_two_eq_zero_or_one k with a | a <;> rcases Nat.mod_two_eq_zero_or_one (m'+1) with b | b <;>
        simp [b, a, show (k+1) % 2 = 1 - k % 2 by omega]
    · have q2 : 2^(j+1) ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [lam_eq (m := m') (by omega) (by omega), ite_eq_right c]
      by_cases d : k ≤ j
      · have : k = j := by omega
        subst this
        rw [ite_eq_left d]
        rcases Nat.mod_two_eq_zero_or_one m' with b | b <;> simp [b, show (m'+1) % 2 = 1 - m' % 2 by omega]
      · rw [ite_eq_right d]
        rcases Nat.mod_two_eq_zero_or_one m' with b | b <;> rcases Nat.mod_two_eq_zero_or_one (k-j) with a | a <;>
          simp [b, a, show (m'+1) % 2 = 1 - m' % 2 by omega, show (k+1-j) % 2 = 1 - (k-j) % 2 by omega]

/-- For odd `n`, an odd number of the `lam (n - 2^i)` is `true`, `i ≥ 1`. -/
theorem T_all {m r e : Nat} (he : e ≤ 3) (h0 : r % 2 = 1) (h2 : r < 2^m) : ∀ k, m ≤ k → T (2^m + r) e k = (if e ≤ r then true else !lam r) := by
  intro k hk; induction k with
  | zero => rw [show m = 0 by omega] at h2; omega
  | succ k ih =>
    by_cases c : m = k + 1
    · subst c
      obtain ⟨j, a, b⟩ := top r (by omega)
      have hj : j < k + 1 := (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt a h2)
      rw [T, T_low he a b h0 hj k (by omega), Nat.add_sub_cancel_left, lam_eq a b]
      have s : (2^(k+1) + e ≤ 2^(k+1) + r) = (e ≤ r) := by simp
      simp only [s]
      by_cases d : k ≤ j
      · have : k = j := by omega
        subst this
        rw [ite_eq_left d]
        by_cases f : e ≤ r <;> rcases Nat.mod_two_eq_zero_or_one k with u | u <;> simp [f, u, show (k+1) % 2 = 1 - k % 2 by omega]
      · rw [ite_eq_right d]
        by_cases f : e ≤ r <;> rcases Nat.mod_two_eq_zero_or_one k with u | u <;> rcases Nat.mod_two_eq_zero_or_one j with v | v <;>
          simp [f, u, v, show (k+1) % 2 = 1 - k % 2 by omega, show (k-j) % 2 = (k % 2 + j % 2) % 2 by omega]
    · have q : 2^(m+1) ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have p : 2^(m+1) = 2*2^m := by rw [Nat.pow_succ]; omega
      have z : ¬ 2^(k+1) + e ≤ 2^m + r := by omega
      rw [T, ih (by omega), ite_eq_right z, Bool.xor_false]

/-- the same sum, without the first copy -/
def S1 (f : Int → Bool) : Nat → Int → Bool
  | 0, _ => false
  | k+1, t => xor (S1 f k t) (f (t - 2^(k+1)))

theorem S_head (f : Int → Bool) (k : Nat) (t : Int) : S f (k+1) t = xor (f (t-1)) (S1 f k t) := by
  induction k with
  | zero => simp [S, S1]
  | succ k ih => rw [S, ih, S1, Bool.xor_assoc]

theorem S1_T {f : Int → Bool} {n e t : Nat} (h : ∀ u : Nat, 1 ≤ u → 2^u + e ≤ n → f ((t:Int) - 2^u) = lam (n - 2^u))
    (h' : ∀ u : Nat, 1 ≤ u → ¬ 2^u + e ≤ n → f ((t:Int) - 2^u) = false) (k : Nat) : S1 f k t = T n e k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [S1, T, ih]
    by_cases z : 2^(k+1) + e ≤ n
    · rw [ite_eq_left z, h _ (by omega) z]
    · rw [ite_eq_right z, h' _ (by omega) z]

/-! ### The right neighbor: the echo from the right -/

variable {x : Nat → Int → Bool}

/-- Rule 90 at every cell from `2` on, and these cells are white at the start -/
structure East (x : Nat → Int → Bool) : Prop where
  rule : ∀ t p, 1 < p → x (t+1) p = xor (x t (p-1)) (x t (p+1))
  white : ∀ p, 1 < p → x 0 p = false

theorem east' (m : East x) (t : Int) (i : Nat) (hi : 1 ≤ i) :
    col x (1+(i:Int)) (t+1) = xor (col x (1+((i-1 : Nat):Int)) t) (col x (1+((i+1 : Nat):Int)) t) := by
  by_cases h : 0 ≤ t
  · rw [col_succ h, col_eq h, col_eq h, m.rule _ _ (by omega)]; congr 2; omega
  · rw [col_neg (t := t) (by omega), col_neg (t := t) (by omega)]
    by_cases e : t + 1 = 0
    · rw [e]; show x 0 _ = false; exact m.white _ (by omega)
    · rw [col_neg (by omega)]; rfl

theorem jump' (m : East x) (k i : Nat) (t : Int) :
    col x (1+((i+2^k : Nat):Int)) (t+2^k) = xor (col x (1+(i:Int)) t) (col x (1+((i+2*2^k : Nat):Int)) t) := by
  induction k generalizing t i with
  | zero =>
    have := east' m t (i+1) (by omega)
    rw [show (2:Int)^0 = 1 from rfl, show i+2^0 = i+1 from rfl, show i+2*2^0 = i+1+1 from rfl, this]; rfl
  | succ k ih =>
    have a := ih (i+2^k) (t+2^k)
    have b := ih i t
    have c := ih (i+2*2^k) t
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    have p' : (2:Int)^(k+1) = 2^k + 2^k := by rw [Int.pow_succ]; omega
    rw [p', ← Int.add_assoc, show i+2^(k+1) = i+2^k+2^k by omega, a, b, show i+2^k+2*2^k = i+2*2^k+2^k by omega, c,
      show i+2*2^k+2*2^k = i+2*2^(k+1) by omega]
    cases col x (1+(i:Int)) t <;> cases col x (1+((i+2*2^k : Nat):Int)) t <;> cases col x (1+((i+2*2^(k+1) : Nat):Int)) t <;> rfl

theorem sum_right (m : East x) (k : Nat) (t : Int) :
    S1 (col x 1) k (t+1) = xor (col x 2 t) (col x (1+((2^k : Nat):Int)) (t+1-2^k)) := by
  induction k with
  | zero => simp [S1]
  | succ k ih =>
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    have p' : (2:Int)^(k+1) = 2^k + 2^k := by rw [Int.pow_succ]; omega
    have j := jump' m k 0 (t+1-2^(k+1))
    rw [show t+1-2^(k+1)+2^k = t+1-2^k by omega, Nat.zero_add, Nat.zero_add, ← p, show 1+((0:Nat):Int) = 1 by omega] at j
    rw [S1, ih, j]
    cases col x 2 t <;> cases col x 1 (t+1-2^(k+1)) <;> cases col x (1+((2^(k+1) : Nat):Int)) (t+1-2^(k+1)) <;> rfl

/-- The second cell to the right is the xor of the colors of the right neighbor `1, 3, 7, 15, …` ticks before. -/
theorem right_echo (m : East x) (k : Nat) (t : Int) (ht : t + 1 < 2^k) : col x 2 t = S1 (col x 1) k (t+1) := by
  rw [sum_right m k t, col_neg (t := t+1-2^k) (by omega), Bool.xor_false]

/-- how many powers of two from `2` on are at most `t+1`, modulo 2 -/
theorem count {f : Int → Bool} {t m : Nat} (h : 2^m ≤ t + 1) (h' : t + 1 < 2^(m+1)) (a : ∀ u : Nat, 1 ≤ u → 2^u ≤ t+1 → f ((t:Int)+1-2^u) = true)
    (b : ∀ u : Nat, 1 ≤ u → ¬ 2^u ≤ t+1 → f ((t:Int)+1-2^u) = false) (k : Nat) : S1 f k ((t:Int)+1) = decide (min k m % 2 = 1) := by
  induction k with
  | zero => simp [S1]
  | succ k ih =>
    rw [S1, ih]
    by_cases z : k + 1 ≤ m
    · have : 2^(k+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) z
      rw [a _ (by omega) (by omega), Nat.min_eq_left z, Nat.min_eq_left (show k ≤ m by omega)]
      rcases Nat.mod_two_eq_zero_or_one k with u | u <;> simp [u, show (k+1) % 2 = 1 - k % 2 by omega]
    · have : 2^(m+1) ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [b _ (by omega) (by omega), Nat.min_eq_right (show m ≤ k+1 by omega), Nat.min_eq_right (show m ≤ k by omega), Bool.xor_false]

/-! ### The two columns -/

theorem even_pow {u : Nat} (h : 1 ≤ u) : 2^u % 2 = 0 := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u-1, by omega⟩
  rw [Nat.pow_succ]; omega

theorem pair_even {u : Nat} (h : u % 2 = 0) : (c u && c (u+1)) = lam (u+1) := by
  unfold c; simp [h, show (u+1) % 2 = 1 by omega]
theorem pair_odd {u : Nat} (h : u % 2 = 1) : (c u && c (u+1)) = lam (u+2) := by
  unfold c; simp [h, show (u+1) % 2 = 0 by omega]

/-- The center and its right neighbor, by induction. -/
theorem columns (m : Three x) (e : East x) (start : ∀ p, x 0 p = decide (p = 0)) (t : Nat) : x t 0 = c t ∧ x t 1 = decide (t % 2 = 1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => rw [start, start]; exact ⟨by decide, by decide⟩
    | succ t =>
      have c0 := (ih t (by omega)).1
      have c1 := (ih t (by omega)).2
      have white : ∀ p, p < 0 → x 0 p = false := fun p h => by rw [start, decide_eq_false (by omega)]
      have two_at : ∀ u : Nat, u < t → two (col x 0) u = (c u && c (u+1)) := fun u h => by
        unfold two; rw [show (u:Int)+1 = ((u+1:Nat):Int) by omega, col_nat, col_nat, (ih u (by omega)).1, (ih (u+1) (by omega)).1]
      have L := pair_echo m white (t+2) t (by have := lt_pow t; rw [Int.pow_succ]; omega)
      rw [col_nat, show t+2 = (t+1)+1 from rfl, S_head] at L
      have back : ∀ {u v : Nat}, u + v = t → (t:Int) - ((v:Nat):Int) = (u:Int) := fun h => by omega
      rcases Nat.mod_two_eq_zero_or_one t with par | par
      · -- an even tick: the center is `lam (t+1)`, the right neighbor is white
        have l : x t (-1) = !lam (t+1) := by
          rcases Nat.eq_zero_or_pos t with z | z
          · subst z; rw [white _ (by decide)]; decide
          · obtain ⟨m', a, b⟩ := top (t+1) (by omega)
            have m1 : 1 ≤ m' := Nat.pos_of_ne_zero fun q => by rw [q, show 2^(0+1) = 2 from rfl] at b; omega
            have ev := even_pow m1
            have p : 2^(m'+1) = 2*2^m' := by rw [Nat.pow_succ]; omega
            have lk : m' ≤ t + 1 := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) a
            have s := S1_T (f := two (col x 0)) (n := t+1) (e := 1) (t := t) (fun u hu h => by
              have ev := even_pow hu
              have := two_at (t-2^u) (by have := Nat.two_pow_pos u; omega)
              rw [show ((t:Int) - 2^u) = ((t-2^u : Nat):Int) by rw [Int.ofNat_sub (by omega)]; simp, this, pair_even (by omega)]; congr 1; omega)
              (fun u hu h => two_neg (by have : ((2^u:Nat):Int) = 2^u := by simp
                                         omega)) (t+1)
            have g := T_all (m := m') (r := t+1-2^m') (e := 1) (by omega) (by omega) (by omega) (t+1) lk
            rw [show 2^m' + (t+1-2^m') = t+1 by omega, ite_eq_left (by omega)] at g
            have q := two_at (t-1) (by omega)
            rw [show ((t-1:Nat):Int) = (t:Int)-1 by omega, pair_odd (by omega), show t-1+2 = t+1 by omega] at q
            rw [L, s, g, q, Bool.xor_true]
        have r : x t 2 = !lam (t+1) := by
          obtain ⟨m', a, b⟩ := top (t+1) (by omega)
          have q := right_echo e (m'+1) t (by exact_mod_cast b)
          rw [col_nat] at q
          rw [q, count (m := m') a b (fun u hu h => by
            have ev := even_pow hu
            rw [show ((t:Int) + 1 - 2^u) = ((t+1-2^u : Nat):Int) by rw [Int.ofNat_sub (by omega)]; simp, col_nat,
              (ih _ (by have := Nat.two_pow_pos u; omega)).2, decide_eq_true (by omega)])
            (fun u hu h => col_neg (by have : ((2^u:Nat):Int) = 2^u := by simp
                                       omega)) (m'+1), lam_eq a b, Nat.min_eq_right (by omega)]
          rcases Nat.mod_two_eq_zero_or_one m' with v | v <;> simp [v]
        have ct : c t = lam (t+1) := by unfold c; simp [par]
        rw [m.zero, m.one, l, r, c0, c1, ct]; unfold c
        cases lam (t+1) <;> simp [par, show (t+1) % 2 = 1 by omega]
      · -- an odd tick: the center and the right neighbor are black
        have l : x t (-1) = !lam (t+2) := by
          obtain ⟨m', a, b⟩ := top (t+2) (by omega)
          have m1 : 1 ≤ m' := Nat.pos_of_ne_zero fun q => by rw [q, show 2^(0+1) = 2 from rfl] at b; omega
          have ev := even_pow m1
          have p : 2^(m'+1) = 2*2^m' := by rw [Nat.pow_succ]; omega
          have lk : m' ≤ t + 1 := by
            have := Nat.lt_two_pow_self (n := m'); omega
          have s := S1_T (f := two (col x 0)) (n := t+2) (e := 3) (t := t) (fun u hu h => by
            have ev := even_pow hu
            have := two_at (t-2^u) (by have := Nat.two_pow_pos u; omega)
            rw [show ((t:Int) - 2^u) = ((t-2^u : Nat):Int) by rw [Int.ofNat_sub (by omega)]; simp, this, pair_odd (by omega)]; congr 1; omega)
            (fun u hu h => two_neg (by have : ((2^u:Nat):Int) = 2^u := by simp
                                       have ev := even_pow hu
                                       omega)) (t+1)
          have g := T_all (m := m') (r := t+2-2^m') (e := 3) (by omega) (by omega) (by omega) (t+1) lk
          rw [show 2^m' + (t+2-2^m') = t+2 by omega] at g
          have q := two_at (t-1) (by omega)
          rw [show ((t-1:Nat):Int) = (t:Int)-1 by omega, pair_even (by omega), show t-1+1 = t by omega] at q
          rw [L, s, g, q, lam_eq a b]
          by_cases z : 3 ≤ t+2-2^m'
          · rw [ite_eq_left z, lam_eq (m := m') (by omega) (by omega), Bool.xor_true]
          · obtain ⟨n, rfl⟩ : ∃ n, m' = n + 1 := ⟨m'-1, by omega⟩
            have p' : 2^(n+1) = 2*2^n := by rw [Nat.pow_succ]; omega
            have pos := Nat.two_pow_pos n
            rw [ite_eq_right z, show t+2-2^(n+1) = 1 by omega, lam_eq (n := t) (m := n) (by omega) (by omega)]
            rcases Nat.mod_two_eq_zero_or_one n with v | v <;> simp [v, show (n+1) % 2 = 1 - n % 2 by omega, show lam 1 = true by decide]
        have ct : c t = true := by unfold c; simp [par]
        rw [m.zero, m.one, l, c0, c1, ct]; unfold c
        cases lam (t+2) <;> simp [par, show (t+1) % 2 = 0 by omega]

/-- the first row with one black cell, at the center -/
def one (p : Int) : Bool := decide (p = 0)

theorem run_east (s : Int → Bool) (w : ∀ p, 1 < p → s p = false) : East (mixed s) where
  rule t p h := by
    show run _ s (t+1) p = _
    rw [run, ite_eq_right (by omega), ite_eq_right (by omega)]
  white p h := w p h

/-- **The center from one black cell.** It is black at every odd tick, and at the even ticks `t` with `⌊log₂ (t+1)⌋` even. -/
theorem center (t : Nat) : mixed one t 0 = (decide (t % 2 = 1) || decide ((t+1).log2 % 2 = 0)) :=
  (columns (run_three _ one) (run_east one fun p h => decide_eq_false (by omega)) (fun _ => rfl) t).1

/-- The right neighbor is black at the odd ticks. -/
theorem right_neighbor (t : Nat) : mixed one t 1 = decide (t % 2 = 1) :=
  (columns (run_three _ one) (run_east one fun p h => decide_eq_false (by omega)) (fun _ => rfl) t).2

/-- **From one black cell the center of this machine never repeats.** -/
theorem never_repeats : ¬ ∃ N d : Nat, 0 < d ∧ ∀ t, N ≤ t → mixed one (t+d) 0 = mixed one t 0 := by
  rintro ⟨N, d, h0, h⟩
  have h2 : ∀ t, N ≤ t → mixed one (t+2*d) 0 = mixed one t 0 := fun t ht => by
    rw [show t + 2*d = t + d + d by omega, h _ (by omega), h _ ht]
  have big : N + 2*d + 4 ≤ 2^(N+2*d+4) := Nat.le_of_lt Nat.lt_two_pow_self
  have key : ∀ k, N + 2*d + 4 ≤ 2^k → False := fun k hk => by
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    have p' : 2^(k+1+1) = 2*2^(k+1) := by rw [Nat.pow_succ]; omega
    have e := h2 (2^(k+1)-2) (by omega)
    have a : (2^(k+1)-2+2*d+1).log2 = k+1 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
    have b : (2^(k+1)-2+1).log2 = k := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
    rw [center, center, a, b, decide_eq_false (show ¬ (2^(k+1)-2+2*d) % 2 = 1 by omega), decide_eq_false (show ¬ (2^(k+1)-2) % 2 = 1 by omega)] at e
    rcases Nat.mod_two_eq_zero_or_one k with v | v <;> simp [v, show (k+1) % 2 = 1 - k % 2 by omega] at e
  exact key _ big

end Ruliology.CellularAutomata.Rule30MixedOneCell
