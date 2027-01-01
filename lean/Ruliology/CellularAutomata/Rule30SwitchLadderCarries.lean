module

public import Ruliology.CellularAutomata.Rule30SwitchLadder
public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
# The switch ladder: periods of rung 2 beyond the square root, by counting binary carries

`Rule30SwitchLadder.two_block` excludes the periods of the centre of rung 2 up to about the square
root of the block length `N`. Here the exponent `1 / 2` becomes `log 2 / log 3 = 0.6309...`.

* `carry_edge`: if `8 * 3 ^ b ≤ 2 ^ k`, then at tick `2 ^ k` the first `4 * 2 ^ b + 1` cells inside
  the right end of rung 2 are white.
* `carry_block`: **if `8 * 3 ^ b ≤ N = 2 ^ (k + 1)`, then every period `p < 2 * 2 ^ b` of the centre
  of rung 2 breaks inside the block of ticks from `N` to `2 N`.**

The proof. As functions of the tick, the cells at a fixed distance from the right end are sums of
the functions `binom2 · x` (`Rule30MahlerLucasEastAlgebra`), and at tick `2 ^ k` such a sum has its
value at tick 0 if all `x < 2 ^ k`. On rung 1 the cell at each distance is one such function or
white. A step of rung 2 multiplies by it, which takes the binary OR of the two indices, and then
sums over the ticks, which adds 1. So an index follows a path of steps `x ↦ x`, `x ↦ x + 1` and
`x ↦ (x ||| v) + 1`, with a fixed mask `v` at each distance (`mask`). `Rule30SwitchLadder` bounds the
growth by `v + 1` per step. But the OR adds only bits that are missing, so a path grows only when
the low bits overflow. Over a block of `2 * 2 ^ a` distances the low `a` bits overflow at most
`most (a - 1)` times: in the first half of a doubled block the masks do not have the next bit, so
only every second overflow is passed on (`halving`). This gives a factor `3 / 2` per doubling of the
distance instead of 2, so the indices grow by 3 and not by 4 (`block`, `most_le`).

Limits. This is about rung 2 only and uses the exact picture of rung 1. For small `N` the condition
of `two_block` can be the better one. In the computed blocks the smallest period is close to `N`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SwitchLadderCarries
open Rule30SwitchLadder
open Rule30MahlerLucasEastAlgebra (binom2 or_multiplication pascal degree_outside subset_bits)

/-! ### Sums of binomial functions -/

/-- The sums of functions `binom2 · x` with indices `x` in `P`. -/
inductive Span (P : Nat → Prop) : (Nat → Bool) → Prop
  | zero : Span P fun _ => false
  | add {a : Nat} {g : Nat → Bool} : P a → Span P g → Span P fun t => xor (binom2 t a) (g t)

theorem Span.mono {P Q : Nat → Prop} (h : ∀ x, P x → Q x) {g : Nat → Bool} (s : Span P g) :
    Span Q g := by
  induction s with
  | zero => exact .zero
  | add a _ ih => exact .add (h _ a) ih

theorem Span.sum {P : Nat → Prop} {f g : Nat → Bool} (hf : Span P f) (hg : Span P g) :
    Span P fun t => xor (f t) (g t) := by
  induction hf with
  | zero => simpa using hg
  | add a _ ih => simp only [Bool.xor_assoc]; exact .add a ih

theorem Span.times {P : Nat → Prop} (v : Nat) {g : Nat → Bool} (s : Span P g) :
    Span (fun x => ∃ y, P y ∧ x = y ||| v) fun t => binom2 t v && g t := by
  induction s with
  | zero => simp only [Bool.and_false]; exact .zero
  | @add a g p _ ih =>
    have e : (fun t => binom2 t v && xor (binom2 t a) (g t)) =
        fun t => xor (binom2 t (a ||| v)) (binom2 t v && g t) := by
      funext t; rw [← or_multiplication]
      cases binom2 t v <;> cases binom2 t a <;> cases g t <;> rfl
    rw [e]; exact .add ⟨a, p, rfl⟩ ih

/-- Summation over the ticks adds 1 to every index. -/
theorem Span.integral {P : Nat → Prop} {g h : Nat → Bool} (s : Span P h) (g0 : g 0 = false)
    (step : ∀ t, g (t + 1) = xor (g t) (h t)) : Span (fun x => ∃ y, P y ∧ x = y + 1) g := by
  have ex : ∃ G : Nat → Bool, G 0 = false ∧ (∀ t, G (t + 1) = xor (G t) (h t)) ∧
      Span (fun x => ∃ y, P y ∧ x = y + 1) G := by
    clear step
    induction s with
    | zero => exact ⟨fun _ => false, rfl, fun _ => rfl, .zero⟩
    | @add a h p _ ih =>
      obtain ⟨G, z, st, sp⟩ := ih
      refine ⟨fun t => xor (binom2 t (a + 1)) (G t), ?_, fun t => ?_, .add ⟨a, p, rfl⟩ sp⟩
      · simp only [z, degree_outside (Nat.succ_pos a)]; rfl
      · simp only [st, pascal]
        cases binom2 t (a + 1) <;> cases binom2 t a <;> cases G t <;> cases h t <;> rfl
  obtain ⟨G, z, st, sp⟩ := ex
  have e : g = G := by
    funext t
    induction t with
    | zero => rw [g0, z]
    | succ t ih => rw [step, st, ih]
  rw [e]; exact sp

theorem binom2_pow (k a : Nat) (h : a < 2 ^ k) : binom2 (2 ^ k) a = binom2 0 a := by
  by_cases c : a = 0
  · subst c; simp [binom2]
  · rw [degree_outside (show 0 < a by omega)]
    cases b : binom2 (2 ^ k) a with
    | false => rfl
    | true =>
      refine absurd (Nat.eq_of_testBit_eq fun j => ?_) c
      rw [Nat.zero_testBit]
      cases q : a.testBit j with
      | false => rfl
      | true =>
        have u := (subset_bits _ _).1 b j q
        rw [Nat.testBit_two_pow] at u
        obtain rfl : k = j := of_decide_eq_true u
        rw [Nat.testBit_lt_two_pow h] at q; cases q

/-- A sum with small indices has the same value at the ticks `2 ^ k` and 0. -/
theorem Span.value {P : Nat → Prop} {g : Nat → Bool} (s : Span P g) (k : Nat)
    (h : ∀ x, P x → x < 2 ^ k) : g (2 ^ k) = g 0 := by
  induction s with
  | zero => rfl
  | add a _ ih => simp only [ih, binom2_pow k _ (h _ a)]

/-! ### Rungs 0 and 1 near the right end -/

theorem zero_even (n t : Nat) : depth 0 (2 * n + 2) t = binom2 t n := by
  induction t generalizing n with
  | zero =>
    unfold depth
    rw [zero_row]
    rcases n with _ | n
    · rfl
    · rw [degree_outside (Nat.succ_pos n)]; exact decide_eq_false (by omega)
  | succ t ih =>
    rw [depth_zero_step, ih]
    rcases n with _ | n
    · rw [depth_out _ _ _ (by omega)]; simp [binom2]
    · rw [show 2 * (n + 1) = 2 * n + 2 by omega, ih, pascal]

theorem zero_odd (n t : Nat) : depth 0 (2 * n + 1) t = false := by
  induction t generalizing n with
  | zero => unfold depth; rw [zero_row]; exact decide_eq_false (by omega)
  | succ t ih =>
    rcases n with _ | n
    · exact depth_out _ _ _ (by omega)
    · rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, depth_zero_step, ih,
        show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, ih]; rfl

/-- The index of the switch at distance `s`, and 0 where rung 1 is white. -/
def mask (s : Nat) : Nat := if s % 2 = 0 then s / 2 else if s / 2 % 2 = 0 then s / 2 + 1 else 0

/-- On rung 1 the cell at distance `s` is one binomial function, or white. -/
theorem one_mask (s : Nat) : (∀ t, depth 1 (s + 2) t = binom2 t (mask s)) ∨
    ∀ t, depth 1 (s + 2) t = false := by
  unfold mask
  obtain ⟨n, h | h⟩ : ∃ n, s = 2 * n ∨ s = 2 * n + 1 := ⟨s / 2, by omega⟩ <;> subst h
  · left; intro t
    rw [show 2 * n + 2 = 2 * n + 1 + 1 by omega, depth_one,
      decide_eq_false (show ¬ (2 * n + 1) % 4 = 2 by omega), show 2 * n + 1 + 1 = 2 * n + 2 by omega,
      zero_even, show 2 * n % 2 = 0 by omega, show 2 * n / 2 = n by omega]
    simp
  · have e (t : Nat) := depth_one (2 * n + 2) t
    simp only [zero_even, show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by omega, zero_odd] at e
    rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, show (2 * n + 1) / 2 = n by omega]
    by_cases c : n % 2 = 0
    · left; intro t
      rw [e, decide_eq_true (show (2 * n + 2) % 4 = 2 by omega), ite_eq_right (by omega), ite_eq_left c]
      have o : decide (t % 2 = 1) = binom2 t 1 := by
        unfold binom2; rw [Nat.and_one_is_mod]
      have q : 1 ||| n = n + 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) m
        rw [Nat.pow_one] at this
        rw [this, Nat.or_comm]
      rw [o, Bool.true_and, or_multiplication, q, Bool.false_xor]
    · right; intro t
      rw [e, decide_eq_false (show ¬ (2 * n + 2) % 4 = 2 by omega)]; simp

/-! ### Paths of indices and their carries -/

/-- A path of indices: at step `n` stay, or take the OR with `w n` and add 1. -/
def path (x : Nat) (w : Nat → Nat) (go : Nat → Bool) : Nat → Nat
  | 0 => x
  | n + 1 => if go n then (path x w go n ||| w n) + 1 else path x w go n

/-- The number of steps in which the low `a` bits overflow. -/
def carries (a x : Nat) (w : Nat → Nat) (go : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => carries a x w go n +
      if go n = true ∧ (path x w go n ||| w n) % 2 ^ a = 2 ^ a - 1 then 1 else 0

theorem path_add (x : Nat) (w : Nat → Nat) (go : Nat → Bool) (m n : Nat) :
    path x w go (m + n) = path (path x w go m) (fun i => w (m + i)) (fun i => go (m + i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc]; simp only [path, ih]

theorem carries_add (a x : Nat) (w : Nat → Nat) (go : Nat → Bool) (m n : Nat) :
    carries a x w go (m + n) = carries a x w go m +
      carries a (path x w go m) (fun i => w (m + i)) (fun i => go (m + i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc]; simp only [carries, ih, path_add, Nat.add_assoc]

/-- Adding 1 changes the part above `K` exactly when the part below overflows. -/
theorem bump (K y : Nat) (hK : 0 < K) : (y + 1) / K = y / K + if y % K = K - 1 then 1 else 0 := by
  have a := Nat.div_add_mod y K
  have b := Nat.mod_lt y hK
  split
  · rename_i c
    rw [show y + 1 = K * (y / K + 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_div_cancel_left _ hK]
  · rename_i c
    rw [show y + 1 = K * (y / K) + (y % K + 1) by omega, Nat.mul_add_div hK,
      Nat.div_eq_of_lt (show y % K + 1 < K by omega)]

theorem overflow_succ (a y : Nat) : y % 2 ^ (a + 1) = 2 ^ (a + 1) - 1 ↔
    y % 2 ^ a = 2 ^ a - 1 ∧ y / 2 ^ a % 2 = 1 := by
  have pos : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have m := Nat.mod_lt y pos
  rw [Nat.pow_succ, Nat.mod_mul]
  generalize 2 ^ a = K at *
  rcases Nat.mod_two_eq_zero_or_one (y / K) with h | h <;> rw [h] <;> omega

theorem or_above (x v a : Nat) (h : v / 2 ^ a % 2 = 0) : (x ||| v) / 2 ^ a % 2 = x / 2 ^ a % 2 := by
  rw [Nat.or_div_two_pow]
  have := Nat.or_mod_two_pow (a := x / 2 ^ a) (b := v / 2 ^ a) (n := 1)
  rw [Nat.pow_one, h, Nat.or_zero] at this
  exact this

/-- Where no mask has bit `a`, only every second overflow of the low `a` bits passes bit `a`. -/
theorem halving (a x : Nat) (w : Nat → Nat) (go : Nat → Bool) (n : Nat)
    (h : ∀ i, i < n → w i / 2 ^ a % 2 = 0) :
    2 * carries (a + 1) x w go n + path x w go n / 2 ^ a % 2 = carries a x w go n + x / 2 ^ a % 2 := by
  induction n with
  | zero => simp [carries, path]
  | succ n ih =>
    have ih := ih fun i hi => h i (by omega)
    have q := or_above (path x w go n) (w n) a (h n (by omega))
    simp only [carries, path]
    cases go n with
    | false => simpa using ih
    | true =>
      simp only [ite_true, true_and, overflow_succ]
      rw [bump _ _ (Nat.pow_pos (by decide))]
      by_cases c : (path x w go n ||| w n) % 2 ^ a = 2 ^ a - 1
      · by_cases d : (path x w go n ||| w n) / 2 ^ a % 2 = 1
        · rw [ite_eq_left ⟨c, d⟩, ite_eq_left c]; omega
        · rw [ite_eq_right (fun e => d e.2), ite_eq_left c]; omega
      · rw [ite_eq_right (fun e => c e.1), ite_eq_right c]; omega

theorem carries_succ_le (a x : Nat) (w : Nat → Nat) (go : Nat → Bool) (n : Nat) :
    carries (a + 1) x w go n ≤ carries a x w go n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [carries, overflow_succ]
    split
    · rename_i c; rw [ite_eq_left ⟨c.1, c.2.1⟩]; omega
    · omega

/-- The bound for the number of overflows of the low `b + 1` bits in one block. -/
def most : Nat → Nat
  | 0 => 3
  | b + 1 => most b + (most b + 1) / 2

theorem most_le (b : Nat) : 2 ^ b * (most b + 1) ≤ 4 * 3 ^ b := by
  induction b with
  | zero => decide
  | succ b ih =>
    calc 2 ^ (b + 1) * (most (b + 1) + 1) = 2 ^ b * (2 * (most b + (most b + 1) / 2 + 1)) := by
          rw [Nat.pow_succ, Nat.mul_assoc]; rfl
      _ ≤ 2 ^ b * ((most b + 1) * 3) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ b * (most b + 1) * 3 := by rw [Nat.mul_assoc]
      _ ≤ 4 * 3 ^ b * 3 := Nat.mul_le_mul_right _ ih
      _ = 4 * 3 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- In block `c` of `2 K` distances, `K` even, the masks are in `K c .. K c + K - 1`, or 0. -/
theorem mask_block (K c i : Nat) (even : K % 2 = 0) (hi : i < 2 * K) :
    mask (2 * K * c + i) = 0 ∨ ∃ r, r < K ∧ mask (2 * K * c + i) = K * c + r := by
  have par : K * c % 2 = 0 := by rw [Nat.mul_mod, even]; simp
  rw [Nat.mul_assoc]
  generalize K * c = m at *
  unfold mask
  by_cases a : i % 2 = 0
  · right; exact ⟨i / 2, by omega, by rw [ite_eq_left (by omega)]; omega⟩
  · by_cases b : i / 2 % 2 = 0
    · right; exact ⟨i / 2 + 1, by omega, by rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega⟩
    · left; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **In a block of `2 * 2 ^ (b + 1)` distances the low `b + 1` bits overflow at most `most b`
times**, for every start. -/
theorem block (b : Nat) : ∀ (c x : Nat) (w : Nat → Nat) (go : Nat → Bool),
    (∀ i, w i = 0 ∨ w i = mask (2 * 2 ^ (b + 1) * c + i)) →
    ∀ n, n ≤ 2 * 2 ^ (b + 1) → carries (b + 1) x w go n ≤ most b := by
  induction b with
  | zero =>
    intro c x w go hw n hn
    have pot (n : Nat) : 2 * carries 1 x w go (n + 1) + path x w go (n + 1) % 2 ≤
        2 * carries 1 x w go n + path x w go n % 2 + 1 + w n % 2 := by
      simp only [carries, path]
      have o : (path x w go n ||| w n) % 2 ≤ path x w go n % 2 + w n % 2 := by
        have := Nat.or_mod_two_pow (a := path x w go n) (b := w n) (n := 1)
        rw [Nat.pow_one] at this
        rw [this]
        rcases Nat.mod_two_eq_zero_or_one (path x w go n) with p | p <;>
          rcases Nat.mod_two_eq_zero_or_one (w n) with q | q <;> rw [p, q] <;> decide
      cases go n with
      | false => simp; omega
      | true =>
        simp only [ite_true, true_and, Nat.pow_one]
        split <;> omega
    have w0 : w 0 % 2 = 0 := by
      rcases hw 0 with h | h <;> rw [h]
      unfold mask; rw [ite_eq_left (by omega)]; omega
    have w3 : w 3 % 2 = 0 := by
      rcases hw 3 with h | h <;> rw [h]
      unfold mask; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have p0 := pot 0
    have p1 := pot 1
    have p2 := pot 2
    have p3 := pot 3
    have z : carries 1 x w go 0 = 0 := rfl
    have z' : path x w go 0 = x := rfl
    show carries 1 x w go n ≤ 3
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    simp only [Nat.zero_add, Nat.reduceAdd] at p0 p1 p2 p3
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  | succ b ih =>
    intro c x w go hw n hn
    have pw : 2 ^ (b + 1 + 1) = 2 * 2 ^ (b + 1) := by rw [Nat.pow_succ 2 (b + 1), Nat.mul_comm]
    have even : 2 ^ (b + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    have pos : 0 < 2 ^ (b + 1) := Nat.pow_pos (by decide)
    have start (i : Nat) : 2 * 2 ^ (b + 1 + 1) * c + i = 2 * 2 ^ (b + 1) * (2 * c) + i := by
      rw [pw, Nat.mul_assoc 2 (2 * _), Nat.mul_assoc 2 (2 ^ (b + 1)), Nat.mul_assoc 2 (2 ^ (b + 1)),
        Nat.mul_left_comm (2 ^ (b + 1)) 2 c]
    have first (n : Nat) (hn : n ≤ 2 * 2 ^ (b + 1)) : carries (b + 1 + 1) x w go n ≤ (most b + 1) / 2 := by
      have a := ih (2 * c) x w go (fun i => by rw [← start]; exact hw i) n hn
      have h := halving (b + 1) x w go n fun i hi => by
        rcases hw i with e | e
        · rw [e]; simp
        · rw [e, start]
          rcases mask_block (2 ^ (b + 1)) (2 * c) i even (by omega) with q | ⟨r, hr, q⟩
          · rw [q]; simp
          · rw [q, Nat.mul_add_div pos, Nat.div_eq_of_lt hr]; omega
      omega
    show _ ≤ most b + (most b + 1) / 2
    by_cases l : n ≤ 2 * 2 ^ (b + 1)
    · have := first n l; omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * 2 ^ (b + 1) + m := ⟨n - 2 * 2 ^ (b + 1), by omega⟩
      have f := first (2 * 2 ^ (b + 1)) (Nat.le_refl _)
      have s := ih (2 * c + 1) (path x w go (2 * 2 ^ (b + 1))) (fun i => w (2 * 2 ^ (b + 1) + i))
        (fun i => go (2 * 2 ^ (b + 1) + i)) (fun i => by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, ← start]; exact hw _) m (by omega)
      have t := carries_succ_le (b + 1) (path x w go (2 * 2 ^ (b + 1))) (fun i => w (2 * 2 ^ (b + 1) + i))
        (fun i => go (2 * 2 ^ (b + 1) + i)) m
      rw [carries_add]; omega

/-- In the first block the masks are below `2 ^ a`, so a path is as high as its overflows. -/
theorem height (a x : Nat) (w : Nat → Nat) (go : Nat → Bool) (n : Nat)
    (h : ∀ i, i < n → w i < 2 ^ a) :
    path x w go n / 2 ^ a = x / 2 ^ a + carries a x w go n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih := ih fun i hi => h i (by omega)
    simp only [carries, path]
    cases go n with
    | false => simpa using ih
    | true =>
      simp only [ite_true, true_and]
      rw [bump _ _ (Nat.pow_pos (by decide)), Nat.or_div_two_pow, Nat.div_eq_of_lt (h n (by omega)),
        Nat.or_zero, ih, Nat.add_assoc]

/-! ### Rung 2 -/

/-- The indices reached after `m` distances. -/
def Reach (m x : Nat) : Prop := ∃ (x0 : Nat) (w : Nat → Nat) (go : Nat → Bool),
  x0 ≤ 1 ∧ (∀ i, w i = 0 ∨ w i = mask i) ∧ x = path x0 w go m

theorem Reach.next {m x : Nat} (h : Reach m x) (u : Nat) (hu : u = 0 ∨ u = mask m) (g : Bool) :
    Reach (m + 1) (if g then (x ||| u) + 1 else x) := by
  obtain ⟨x0, w, go, h0, hw, rfl⟩ := h
  refine ⟨x0, fun i => if i = m then u else w i, fun i => if i = m then g else go i, h0, fun i => ?_, ?_⟩
  · by_cases c : i = m
    · subst c; simpa using hu
    · simpa [c] using hw i
  · have same : ∀ n, n ≤ m → path x0 (fun i => if i = m then u else w i)
        (fun i => if i = m then g else go i) n = path x0 w go n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        simp only [path, ih (by omega), ite_eq_right (show ¬ n = m by omega)]
    simp only [path, same m (Nat.le_refl m), ite_true]

theorem Reach.bound {b m x : Nat} (h : Reach m x) (hm : m ≤ 2 * 2 ^ (b + 1)) : x < 8 * 3 ^ b := by
  obtain ⟨x0, w, go, h0, hw, rfl⟩ := h
  have even : 2 ^ (b + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
  have pos : 0 < 2 ^ (b + 1) := Nat.pow_pos (by decide)
  have two : 2 ≤ 2 ^ (b + 1) := by omega
  have c := block b 0 x0 w go (fun i => by simpa using hw i) m hm
  have e := height (b + 1) x0 w go m fun i hi => by
    rcases hw i with q | q
    · omega
    · have := mask_block (2 ^ (b + 1)) 0 i even (by omega)
      simp only [Nat.mul_zero, Nat.zero_add] at this
      rcases this with z | ⟨r, hr, z⟩ <;> omega
  rw [Nat.div_eq_of_lt (show x0 < 2 ^ (b + 1) by omega), Nat.zero_add] at e
  have l := (Nat.div_lt_iff_lt_mul pos).1 (show path x0 w go m / 2 ^ (b + 1) < most b + 1 by omega)
  have q := most_le b
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (most b + 1)] at l
  omega

theorem two_start (d : Nat) (h : 0 < d) : depth 2 (d + 2) 0 = false := by
  unfold depth; rw [zero_row]; exact decide_eq_false (by omega)

theorem two_end (t : Nat) : depth 2 2 t = true := by
  induction t with
  | zero => unfold depth; rw [zero_row]; rfl
  | succ t ih => rw [depth_succ_step, ih, depth_out _ 0 _ (by omega), depth_out _ 1 _ (by omega)]; simp

/-- On rung 2 the cell at distance `m + 1` is a sum with indices reached after `m` distances. -/
theorem two_span (m : Nat) : Span (Reach m) (depth 2 (m + 3)) := by
  have now {m : Nat} {x : Nat} (h : Reach m x) : Reach (m + 1) x := by
    simpa using h.next 0 (.inl rfl) false
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | m
    · have s : Span (fun x => x = 0) (fun t => xor (binom2 t 0) false) := .add rfl .zero
      refine (s.integral (g := depth 2 3) (two_start 1 (by omega)) fun t => ?_).mono ?_
      · rw [depth_succ_step 1 1, depth_out _ 1 _ (by omega), depth_out _ 1 _ (by omega), two_end]
        simp [binom2]
      · rintro x ⟨y, rfl, rfl⟩
        exact ⟨1, fun _ => 0, fun _ => false, by omega, fun _ => .inl rfl, rfl⟩
    · have one := ih m (by omega)
      have low : Span (Reach m) (depth 2 (m + 2)) := by
        rcases m with _ | m
        · have e : depth 2 (0 + 2) = fun t => xor (binom2 t 0) false := by
            funext t; rw [two_end]; simp [binom2]
          rw [e]
          exact .add ⟨0, fun _ => 0, fun _ => false, by omega, fun _ => .inl rfl, rfl⟩ .zero
        · exact (ih m (by omega)).mono fun x h => now h
      have plus {y : Nat} (h : Reach m y) : Reach (m + 1) (y + 1) := by
        simpa using h.next 0 (.inl rfl) true
      have st (t : Nat) : depth 2 (m + 2 + 2) (t + 1) = xor (depth 2 (m + 2 + 2) t)
          (xor (depth 2 (m + 2) t) (!depth 1 (m + 2) t && depth 2 (m + 3) t)) :=
        depth_succ_step 1 (m + 2) t
      rcases one_mask m with g | g
      · have prod := one.times (mask m)
        have all := (low.mono (Q := fun x => Reach m x ∨ ∃ y, Reach m y ∧ x = y ||| mask m)
          fun x h => .inl h).sum ((one.mono fun x h => .inl h).sum (prod.mono fun x h => .inr h))
        refine (all.integral (g := depth 2 (m + 1 + 3)) (two_start _ (by omega)) fun t => ?_).mono ?_
        · rw [show m + 1 + 3 = m + 2 + 2 by omega, st, g]
          cases binom2 t (mask m) <;> cases depth 2 (m + 2 + 2) t <;> cases depth 2 (m + 2) t <;>
            cases depth 2 (m + 3) t <;> rfl
        · rintro x ⟨y, h | ⟨z, h, rfl⟩, rfl⟩
          · exact plus h
          · simpa using h.next (mask m) (.inr rfl) true
      · refine ((low.sum one).integral (g := depth 2 (m + 1 + 3)) (two_start _ (by omega))
          fun t => ?_).mono ?_
        · rw [show m + 1 + 3 = m + 2 + 2 by omega, st, g]; simp
        · rintro x ⟨y, h, rfl⟩
          exact plus h

/-- **White cells inside the right end of rung 2**: `4 * 2 ^ b + 1` of them at tick `2 ^ k`, if
`8 * 3 ^ b ≤ 2 ^ k`. -/
theorem carry_edge (b k d : Nat) (h : 8 * 3 ^ b ≤ 2 ^ k) (pos : 0 < d) (hd : d ≤ 4 * 2 ^ b + 1) :
    ladder 2 (2 ^ k) (((2 ^ k : Nat) : Int) - d) = false := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have v := (two_span m).value k fun x hx =>
    Nat.lt_of_lt_of_le (hx.bound (b := b) (by rw [Nat.pow_succ]; omega)) h
  rw [two_start (m + 1) (by omega)] at v
  unfold depth at v
  rwa [show ((2 ^ k : Nat) : Int) + 2 - ((m + 3 : Nat) : Int) = ((2 ^ k : Nat) : Int) - ((m + 1 : Nat) : Int) by omega] at v

/-- **Periods beyond the square root.** Let `N = 2 ^ (k + 1)` and `8 * 3 ^ b ≤ N`. Then for every
`p` from 1 to `2 * 2 ^ b - 1`, two ticks at distance `p` of the block from `N` to `2 N` have
different colours at the centre of rung 2. With the largest `b`, `2 ^ b` is at least a constant
times `N ^ (log 2 / log 3)`. -/
theorem carry_block (p k b : Nat) (hp : 1 ≤ p) (hb : p < 2 * 2 ^ b) (h : 8 * 3 ^ b ≤ 2 ^ (k + 1)) :
    ∃ t, 2 ^ (k + 1) ≤ t ∧ t + p + 2 < 2 ^ (k + 2) ∧ ladder 2 (t + p) 0 ≠ ladder 2 t 0 := by
  have le : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by decide) b
  have pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
  exact block_of_edge p k hp (by omega) fun d a c => carry_edge b (k + 1) d h a (by omega)

end Ruliology.CellularAutomata.Rule30SwitchLadderCarries
