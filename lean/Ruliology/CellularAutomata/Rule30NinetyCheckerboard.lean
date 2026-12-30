module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 and Rule 90 on a checkerboard

A cell uses Rule 30 when tick plus column is even and Rule 90 otherwise. The start is one
black cell at `0`. So half of all cells use Rule 30.

* `law`: every cell inside the light cone is a binomial coefficient modulo two.
* `centre_iff`: the centre is black exactly at the ticks `2 ^ k - 1`.
* `centre_not_periodic`: the centre is not eventually periodic.

Limits. The two colors separate: cells with `t + i` even never read what the Rule 30 cells
add, and they follow Rule 90 alone. The law is for this start only. It says nothing about
Rule 30 itself, where such a separation is not known.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NinetyCheckerboard
open Rule30Jen (rule EventuallyPeriodic)

/-- Rule 30 at the cells with `t + i` even, Rule 90 at the others, one black cell. -/
def board : Nat → Int → Bool
  | 0, i => decide (i = 0)
  | t + 1, i =>
    if ((t : Int) + i) % 2 = 0 then rule (board t (i - 1)) (board t i) (board t (i + 1))
    else xor (board t (i - 1)) (board t (i + 1))

/-- The binomial coefficient `a + b` over `a`, modulo two. -/
def pascal : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => true
  | a + 1, b + 1 => xor (pascal a (b + 1)) (pascal (a + 1) b)

@[simp] theorem pascal_zero_left (b : Nat) : pascal 0 b = true := by simp [pascal]
@[simp] theorem pascal_zero_right (a : Nat) : pascal a 0 = true := by cases a <;> simp [pascal]
theorem pascal_succ (a b : Nat) :
    pascal (a + 1) (b + 1) = xor (pascal a (b + 1)) (pascal (a + 1) b) := by simp [pascal]

/-- The three parts of the law at tick `t`: even squares, odd squares, outside the cone. -/
def Law (t : Nat) : Prop :=
  (∀ a b : Nat, a + b = t → board t ((a : Int) - b) = pascal a b) ∧
  (∀ a b : Nat, a + b + 1 = t → board t ((a : Int) - b) = pascal a (b + 1)) ∧
  (∀ i : Int, i < -(t : Int) ∨ (t : Int) < i → board t i = false)

theorem law (t : Nat) : Law t := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro a b h
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      simp [board]
    · intro a b h; omega
    · intro i h
      have : i ≠ 0 := by omega
      simp [board, this]
  | succ t ih =>
    obtain ⟨even, odd, out⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro a b h
      have par : ¬ ((t : Int) + ((a : Int) - b)) % 2 = 0 := by omega
      rw [board, ite_eq_right par]
      rcases a with _ | a
      · rcases b with _ | b
        · omega
        · rw [out _ (by omega), show ((0 : Nat) : Int) - ((b + 1 : Nat) : Int) + 1 = ((0 : Nat) : Int) - b by omega,
            even 0 b (by omega)]
          simp
      · rcases b with _ | b
        · rw [out (((a + 1 : Nat) : Int) - ((0 : Nat) : Int) + 1) (by omega),
            show ((a + 1 : Nat) : Int) - ((0 : Nat) : Int) - 1 = (a : Int) - (0 : Nat) by omega,
            even a 0 (by omega)]
          simp
        · rw [show ((a + 1 : Nat) : Int) - ((b + 1 : Nat) : Int) - 1 = (a : Int) - ((b + 1 : Nat) : Int) by omega,
            show ((a + 1 : Nat) : Int) - ((b + 1 : Nat) : Int) + 1 = ((a + 1 : Nat) : Int) - b by omega,
            even a (b + 1) (by omega), even (a + 1) b (by omega), pascal_succ]
    · intro a b h
      have par : ((t : Int) + ((a : Int) - b)) % 2 = 0 := by omega
      have left : board t ((a : Int) - b - 1) = xor (pascal a (b + 1)) (pascal a b) := by
        rcases a with _ | a
        · rw [out _ (by omega)]; simp
        · rw [show ((a + 1 : Nat) : Int) - b - 1 = (a : Int) - b by omega, odd a b (by omega),
            pascal_succ]
          cases pascal a (b + 1) <;> cases pascal (a + 1) b <;> rfl
      have right : (board t ((a : Int) - b) || board t ((a : Int) - b + 1)) = pascal a b := by
        rw [even a b (by omega)]
        rcases b with _ | b
        · simp
        · rw [show (a : Int) - ((b + 1 : Nat) : Int) + 1 = (a : Int) - b by omega, odd a b (by omega)]
          simp
      rw [board, ite_eq_left par, rule, right, left]
      cases pascal a (b + 1) <;> cases pascal a b <;> rfl
    · intro i h
      rw [board, out (i - 1) (by omega), out i (by omega), out (i + 1) (by omega)]
      simp [rule]

theorem pascal_comm (a b : Nat) : pascal a b = pascal b a := by
  induction a generalizing b with
  | zero => simp
  | succ a iha =>
    induction b with
    | zero => simp
    | succ b ihb => rw [pascal_succ, pascal_succ, iha (b + 1), ihb, Bool.xor_comm]

theorem pascal_diag (a : Nat) : pascal (a + 1) (a + 1) = false := by
  rw [pascal_succ, pascal_comm a (a + 1)]; simp

/-- Halving both arguments. -/
theorem pascal_double (n : Nat) : ∀ a b : Nat, a + b = n →
    pascal (2 * a) (2 * b) = pascal a b ∧ pascal (2 * a + 1) (2 * b) = pascal a b ∧
    pascal (2 * a) (2 * b + 1) = pascal a b ∧ pascal (2 * a + 1) (2 * b + 1) = false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b h
    have first : pascal (2 * a) (2 * b) = pascal a b := by
      rcases a with _ | a
      · simp
      · rcases b with _ | b
        · simp
        · rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, show 2 * (b + 1) = (2 * b + 1) + 1 by omega,
            pascal_succ]
          have h1 := (ih (a + (b + 1)) (by omega) a (b + 1) rfl).2.1
          have h2 := (ih ((a + 1) + b) (by omega) (a + 1) b rfl).2.2.1
          rw [show 2 * (b + 1) = 2 * b + 1 + 1 by omega] at h1
          rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega] at h2
          rw [h1, h2, ← pascal_succ]
    have second : pascal (2 * a + 1) (2 * b) = pascal a b := by
      rcases b with _ | b
      · simp
      · have h3 := (ih (a + b) (by omega) a b rfl).2.2.2
        rw [show 2 * (b + 1) = (2 * b + 1) + 1 by omega] at first ⊢
        rw [pascal_succ, h3, first]; simp
    have third : pascal (2 * a) (2 * b + 1) = pascal a b := by
      rcases a with _ | a
      · simp
      · have h3 := (ih (a + b) (by omega) a b rfl).2.2.2
        rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega] at first ⊢
        rw [pascal_succ, h3, first]; simp
    exact ⟨first, second, third, by rw [pascal_succ, third, second]; simp⟩

theorem pascal_next (n : Nat) : pascal n (n + 1) = true ↔ ∃ k, n + 1 = 2 ^ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rcases hm with rfl | rfl
    · rw [(pascal_double _ m m rfl).2.2.1]
      rcases m with _ | m
      · simp; exact ⟨0, rfl⟩
      · rw [pascal_diag]
        constructor
        · intro h; cases h
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · simp at hk
          · rw [Nat.pow_succ] at hk; omega
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, (pascal_double _ m (m + 1) rfl).2.1,
        ih m (by omega)]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk; omega
        · exact ⟨k, by rw [Nat.pow_succ] at hk; omega⟩

/-- The centre is black exactly at the ticks one below a power of two. -/
theorem centre_iff (t : Nat) : board t 0 = true ↔ ∃ k, t + 1 = 2 ^ k := by
  obtain ⟨m, hm⟩ : ∃ m, t = 2 * m ∨ t = 2 * m + 1 := ⟨t / 2, by omega⟩
  rcases hm with rfl | rfl
  · have h := (law (2 * m)).1 m m (by omega)
    rw [show (m : Int) - m = 0 by omega] at h
    rw [h, ← pascal_next, (pascal_double _ m m rfl).2.2.1]
  · have h := (law (2 * m + 1)).2.1 m m (by omega)
    rw [show (m : Int) - m = 0 by omega] at h
    rw [h, pascal_next]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩
    · rintro ⟨k, hk⟩
      rcases k with _ | k
      · simp at hk
      · exact ⟨k, by rw [Nat.pow_succ] at hk; omega⟩

/-- The centre is not eventually periodic. -/
theorem centre_not_periodic : ¬ EventuallyPeriodic (fun t => board t 0) := by
  rintro ⟨T, p, hp, h⟩
  have large : T + p + 1 < 2 ^ (T + p + 1) := Nat.lt_two_pow_self
  have black := (centre_iff (2 ^ (T + p + 1) - 1)).2 ⟨T + p + 1, by omega⟩
  have again := h (2 ^ (T + p + 1) - 1) (by omega)
  simp only at again
  rw [black] at again
  obtain ⟨j, hj⟩ := (centre_iff _).1 again
  have lo : T + p + 1 < j := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
  have hi : j < T + p + 1 + 1 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by rw [Nat.pow_succ 2 (T + p + 1)]; omega)
  omega

end Ruliology.CellularAutomata.Rule30NinetyCheckerboard
