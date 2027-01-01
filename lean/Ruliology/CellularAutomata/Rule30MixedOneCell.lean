module

public import Ruliology.CellularAutomata.Rule30ThreeRepeats

/-!
# One black cell between two Rule 90 half-lines: the center, tick by tick

Rule 30 at the cells `-1`, `0`, `1` and Rule 90 at every other cell (`Rule30ThreeRepeats.mixed`). It is not Rule 30, and nothing here decides Problem 1.

The formula `c`: black at tick `t` exactly if `t` is odd or `⌊log₂ (t+1)⌋` is even. So it is black at every tick or only at every second tick, and this changes at the powers
of two. It has no period, from any tick on (`c_not_periodic`).

* `center_iff`: let the first row be white left of the center and black at the center. Then the center follows the formula at every tick exactly if the right neighbor is white at
  every tick at which the center is white. Nothing else is assumed about the right half; the cells from `2` on may follow any rule.
* `odd_cells_free`: if the first row is white left of `0`, black at `0`, white at `1` and at the even cells from `2` on, the center follows the formula and is not eventually
  periodic, **whatever the odd cells from `3` on are**. There may be infinitely many black ones.
* `center`: from one black cell, at the center, the center follows the formula.
* `right_neighbor`: from one black cell the right neighbor is black exactly at the odd ticks.
* `never_repeats`: so from one black cell the center is not eventually periodic.
* `right_echo`: beside a Rule 90 right half that is white at the start, cell `2` is the xor of the colors of cell `1` at the delays `1, 3, 7, 15, …`. It is
  `Rule30NinetyWest.left_echo`, read in the mirror.

`Rule30ThreeRepeats` has a first row with infinitely many cells to choose from whose center repeats with period 1536, and leaves the start with one black cell open. This module
settles that start.

**Method.** The left neighbor is the echo of the pairs of the center (`Rule30PairEcho.pair_echo`). As long as the center follows the formula, this is a sum over the numbers
`n - 2^i`, where `n` is the odd one of `t+1`, `t+2`. An odd number of these has an even `⌊log₂⌋` (`T_all`), so the left neighbor is known too (`left`). The right neighbor matters
only at the ticks with a white center, and there it is white. So the formula goes on from tick to tick (`follow`). Rule 90 never mixes the cells with `t + p` even and those with
`t + p` odd (`even_ninety`). At an even tick the right neighbor is white, and the next one is known by the echo from the right (`right_echo`). At an odd tick the right neighbor is
black and hides cell `2`, the only way in for the odd cells of the first row (`columns`).

**Limits.** `odd_cells_free` is not the complete list of right halves. By computer, for the first 1,500 ticks: among the 2,047 starts with black cells in `-5, …, 5` exactly 12
follow the formula. Four of them are covered here, with black cells at `0`; `0, 3`; `0, 5`; `0, 3, 5`. The others are `0, 1`; `0, 4`; `0, 2, 3`; `0, 4, 5`; `0, 2, 3, 5`;
`0, 1, 4, 5`; `0, 3, 4, 5`; `0, 2, 3, 4, 5`. From many other finite starts, for example one black cell beside the center, the center of this machine looks random in computer tests,
and nothing is proved about them.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MixedOneCell

open Rule30PairEcho
open Rule30ThreeRepeats (mixed lt_pow)
open Rule30NinetyWest (echo left_echo)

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

/-! ### The center -/

variable {x : Nat → Int → Bool}

theorem even_pow {u : Nat} (h : 1 ≤ u) : 2^u % 2 = 0 := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u-1, by omega⟩
  rw [Nat.pow_succ]; omega

theorem pair_even {u : Nat} (h : u % 2 = 0) : (c u && c (u+1)) = lam (u+1) := by
  unfold c; simp [h, show (u+1) % 2 = 1 by omega]
theorem pair_odd {u : Nat} (h : u % 2 = 1) : (c u && c (u+1)) = lam (u+2) := by
  unfold c; simp [h, show (u+1) % 2 = 0 by omega]

/-- The left neighbor, as long as the center follows `c`. -/
theorem left (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (t : Nat) (h : ∀ u, u ≤ t → x u 0 = c u) :
    x t (-1) = !lam (if t % 2 = 0 then t+1 else t+2) := by
  have two_at : ∀ u : Nat, u < t → two (col x 0) u = (c u && c (u+1)) := fun u hu => by
    unfold two; rw [show (u:Int)+1 = ((u+1:Nat):Int) by omega, col_nat, col_nat, h u (by omega), h (u+1) (by omega)]
  have L := pair_echo m white (t+2) t (by have := lt_pow t; rw [Int.pow_succ]; omega)
  rw [col_nat, show t+2 = (t+1)+1 from rfl, S_head] at L
  rcases Nat.mod_two_eq_zero_or_one t with par | par
  · rw [ite_eq_left par]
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
  · rw [ite_eq_right (by omega)]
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

/-- The center follows `c` as long as the right neighbor is white whenever the center is white. Only the left side is used. -/
theorem follow (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (black : x 0 0 = true) (t : Nat)
    (h : ∀ s, s < t → x s 0 = false → x s 1 = false) : x t 0 = c t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have ih : ∀ u, u < t → x u 0 = c u := fun u hu => ih u hu fun s hs => h s (by omega)
    cases t with
    | zero => rw [black]; decide
    | succ t =>
      have hide := h t (by omega)
      have e0 := ih t (by omega)
      rw [m.zero, left m white t fun u hu => ih u (by omega)]
      rcases Nat.mod_two_eq_zero_or_one t with par | par
      · have ct : c t = lam (t+1) := by unfold c; simp [par]
        have n : c (t+1) = true := by unfold c; simp [show (t+1) % 2 = 1 by omega]
        rw [ct] at e0
        rw [n, e0, ite_eq_left par]
        cases e : lam (t+1)
        · rw [hide (e0.trans e)]; rfl
        · rfl
      · have ct : c t = true := by unfold c; simp [par]
        have n : c (t+1) = lam (t+2) := by unfold c; simp [show (t+1) % 2 = 0 by omega]
        rw [n, e0, ct, ite_eq_right (show ¬ t % 2 = 0 by omega)]
        cases lam (t+2) <;> rfl

/-- **The center follows the formula exactly if the right neighbor is white at every tick at which the center is white.** The first row is white left of the
center and black at the center; nothing else is assumed about it, and nothing about the cells from `2` on. -/
theorem center_iff (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (black : x 0 0 = true) :
    (∀ t, x t 0 = c t) ↔ ∀ t, x t 0 = false → x t 1 = false := by
  refine ⟨fun h t e => ?_, fun h t => follow m white black t fun s _ => h s⟩
  have n := h (t+1)
  have ct := h t
  rw [e] at ct
  have par : t % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one t with p | p
    · exact p
    · unfold c at ct; simp [p] at ct
  have l : lam (t+1) = false := by unfold c at ct; simpa [par] using ct.symm
  have o : c (t+1) = true := by unfold c; simp [show (t+1) % 2 = 1 by omega]
  rw [m.zero, left m white t fun u _ => h u, e, o, ite_eq_left par, l] at n
  cases r : x t 1
  · rfl
  · rw [r] at n; cases n

/-- The formula has no period, from any tick on. -/
theorem c_not_periodic : ¬ Rule30Jen.EventuallyPeriodic c := by
  rintro ⟨N, d, h0, h⟩
  have h2 : ∀ t, N ≤ t → c (t+2*d) = c t := fun t ht => by
    rw [show t + 2*d = t + d + d by omega, h _ (by omega), h _ ht]
  have big : N + 2*d + 4 ≤ 2^(N+2*d+4) := Nat.le_of_lt Nat.lt_two_pow_self
  have key : ∀ k, N + 2*d + 4 ≤ 2^k → False := fun k hk => by
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    have p' : 2^(k+1+1) = 2*2^(k+1) := by rw [Nat.pow_succ]; omega
    have e := h2 (2^(k+1)-2) (by omega)
    unfold c at e
    rw [lam_eq (m := k+1) (by omega) (by omega), lam_eq (m := k) (by omega) (by omega),
      decide_eq_false (show ¬ (2^(k+1)-2+2*d) % 2 = 1 by omega), decide_eq_false (show ¬ (2^(k+1)-2) % 2 = 1 by omega)] at e
    rcases Nat.mod_two_eq_zero_or_one k with v | v <;> simp [v, show (k+1) % 2 = 1 - k % 2 by omega] at e
  exact key _ big

/-! ### One black cell: the echo from the right -/

/-- If the cells from `2` on follow Rule 90 and are white at the start, cell `2` is the xor of cell `1` at the delays `1, 3, 7, 15, …`. Mirror image of
`Rule30NinetyWest.left_echo`. -/
theorem right_echo (east : ∀ t p, 1 < p → x (t+1) p = xor (x t (p-1)) (x t (p+1))) (white : ∀ p, 1 < p → x 0 p = false) {k t : Nat}
    (lo : 2^k ≤ t+1) (hi : t+1 < 2^(k+1)) : x t 2 = echo (fun s => x s 1) k t := by
  have h := left_echo (x := fun t p => x t (1-p)) (M := 0) (fun t p h => by
    show x (t+1) (1-p) = xor (x t (1-(p-1))) (x t (1-(p+1)))
    rw [east t _ (by omega), Bool.xor_comm, show 1 - p - 1 = 1 - (p+1) by omega, show 1 - p + 1 = 1 - (p-1) by omega])
    (fun p h => white _ (by omega)) lo (by omega)
  simpa using h

/-- the echo of a column that is black at the odd ticks, at an even tick -/
theorem echo_odd {f : Nat → Bool} {t : Nat} (par : t % 2 = 0) (h : ∀ s, s ≤ t → f s = decide (s % 2 = 1)) (k : Nat) (hk : 2^k ≤ t+1) :
    echo f k t = decide (k % 2 = 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ev := even_pow (u := k+1) (by omega)
    have pos := Nat.two_pow_pos k
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    rw [echo, ih (by omega), h _ (by omega), decide_eq_true (show (t+1-2^(k+1)) % 2 = 1 by omega)]
    rcases Nat.mod_two_eq_zero_or_one k with u | u <;> simp [u, show (k+1) % 2 = 1 - k % 2 by omega]

/-- The cells seen at the ticks of one parity: cell `p` at tick `t` if `t + p` is even, white otherwise. Rule 90 never mixes the two parities. -/
def even (x : Nat → Int → Bool) (t : Nat) (p : Int) : Bool := decide (((t:Int) + p) % 2 = 0) && x t p

theorem even_ninety (east : ∀ t p, 1 < p → x (t+1) p = xor (x t (p-1)) (x t (p+1))) (t : Nat) (p : Int) (h : 1 < p) :
    even x (t+1) p = xor (even x t (p-1)) (even x t (p+1)) := by
  unfold even
  rw [east t p h]
  by_cases e : ((t:Int) + p) % 2 = 0
  · rw [decide_eq_false (show ¬ (((t+1:Nat):Int) + p) % 2 = 0 by omega), decide_eq_false (show ¬ ((t:Int) + (p-1)) % 2 = 0 by omega),
      decide_eq_false (show ¬ ((t:Int) + (p+1)) % 2 = 0 by omega)]; rfl
  · rw [decide_eq_true (show (((t+1:Nat):Int) + p) % 2 = 0 by omega), decide_eq_true (show ((t:Int) + (p-1)) % 2 = 0 by omega),
      decide_eq_true (show ((t:Int) + (p+1)) % 2 = 0 by omega)]; simp

/-- Rule 30 at the cells `-1`, `0`, `1` and Rule 90 from `2` on. The first row is white left of `0`, black at `0`, white at `1` and at the even cells from `2` on. The
odd cells from `3` on are arbitrary. Then the center follows `c`, and its right neighbor is black exactly at the odd ticks. -/
theorem columns (m : Three x) (east : ∀ t p, 1 < p → x (t+1) p = xor (x t (p-1)) (x t (p+1))) (white : ∀ p, p < 0 → x 0 p = false)
    (black : x 0 0 = true) (first : x 0 1 = false) (evens : ∀ p, 1 < p → p % 2 = 0 → x 0 p = false) (t : Nat) :
    x t 0 = c t ∧ x t 1 = decide (t % 2 = 1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    refine ⟨follow m white black t fun s hs e => ?_, ?_⟩
    · rw [(ih s hs).1] at e
      rw [(ih s hs).2]
      rcases Nat.mod_two_eq_zero_or_one s with p | p
      · simp [p]
      · unfold c at e; simp [p] at e
    · cases t with
      | zero => exact first
      | succ t =>
        rw [m.one, (ih t (by omega)).1, (ih t (by omega)).2]
        rcases Nat.mod_two_eq_zero_or_one t with par | par
        · obtain ⟨m', a, b⟩ := top (t+1) (by omega)
          have e := right_echo (x := even x) (even_ninety east) (fun p h => by
            by_cases q : p % 2 = 0
            · unfold even; rw [evens p h q, Bool.and_false]
            · unfold even; simp [q]) a b
          rw [echo_odd par (fun s hs => by
            show (decide (((s:Int) + 1) % 2 = 0) && x s 1) = _
            rw [(ih s (by omega)).2]
            rcases Nat.mod_two_eq_zero_or_one s with q | q
            · rw [decide_eq_false (show ¬ ((s:Int) + 1) % 2 = 0 by omega), decide_eq_false (show ¬ s % 2 = 1 by omega)]; rfl
            · rw [decide_eq_true (show ((s:Int) + 1) % 2 = 0 by omega), decide_eq_true q]; rfl) m' a] at e
          rw [show x t 2 = even x t 2 by unfold even; simp [show ((t:Int) + 2) % 2 = 0 by omega], e]
          unfold c; rw [lam_eq a b]
          rcases Nat.mod_two_eq_zero_or_one m' with v | v <;> simp [v, par, show (t+1) % 2 = 1 by omega]
        · unfold c; simp [par, show (t+1) % 2 = 0 by omega]

theorem mixed_east (r : Int → Bool) (t : Nat) (p : Int) (h : 1 < p) : mixed r (t+1) p = xor (mixed r t (p-1)) (mixed r t (p+1)) := by
  show run _ r (t+1) p = _
  rw [run, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The odd cells have no influence.** Let the first row be white left of `0`, black at `0`, white at `1` and at the even cells from `2` on. Whatever the odd cells
from `3` on are, the center is black exactly at the ticks `t` with `t` odd or `⌊log₂ (t+1)⌋` even, and it is not eventually periodic. -/
theorem odd_cells_free (r : Int → Bool) (white : ∀ p, p < 0 → r p = false) (black : r 0 = true) (first : r 1 = false)
    (evens : ∀ p, 1 < p → p % 2 = 0 → r p = false) :
    (∀ t, mixed r t 0 = (decide (t % 2 = 1) || decide ((t+1).log2 % 2 = 0))) ∧ ¬ Rule30Jen.EventuallyPeriodic fun t => mixed r t 0 := by
  have h : ∀ t, mixed r t 0 = c t := fun t => (columns (run_three _ r) (mixed_east r) white black first evens t).1
  exact ⟨h, by rw [show (fun t => mixed r t 0) = c from funext h]; exact c_not_periodic⟩

/-- the first row with one black cell, at the center -/
def one (p : Int) : Bool := decide (p = 0)

/-- The center and its right neighbor from one black cell. -/
theorem one_columns (t : Nat) : mixed one t 0 = c t ∧ mixed one t 1 = decide (t % 2 = 1) :=
  columns (run_three _ one) (mixed_east one) (fun _ h => decide_eq_false (by omega)) rfl rfl (fun _ h _ => decide_eq_false (by omega)) t

/-- **The center from one black cell.** It is black at every odd tick, and at the even ticks `t` with `⌊log₂ (t+1)⌋` even. -/
theorem center (t : Nat) : mixed one t 0 = (decide (t % 2 = 1) || decide ((t+1).log2 % 2 = 0)) := (one_columns t).1

/-- The right neighbor is black at the odd ticks. -/
theorem right_neighbor (t : Nat) : mixed one t 1 = decide (t % 2 = 1) := (one_columns t).2

/-- **From one black cell the center of this machine never repeats.** -/
theorem never_repeats : ¬ Rule30Jen.EventuallyPeriodic fun t => mixed one t 0 := by
  rw [show (fun t => mixed one t 0) = c from funext center]; exact c_not_periodic

end Ruliology.CellularAutomata.Rule30MixedOneCell
