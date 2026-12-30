module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 on every `K`-th column, Rule 150 on the others

`mixed K` uses Rule 30 at the columns divisible by `K` and Rule 150 (the XOR of all three
cells) at the others. The start is one black cell at `0`.

* `copy_iff`: after `K` ticks the row is exactly two black cells, at `-K` and `K`, if and only
  if `K = 2` or `K = 6`.
* `centre_white`: for `K = 2` and `K = 6` the centre is white from tick 2 on.
* `column_iff`, `column_not_periodic`: for `K = 2` the column at `-2` is black exactly at the
  ticks `2 n` and `2 n + 1` with `n + 1 = 2 ^ k`, `k ≥ 1`, and is not eventually periodic.

So one black cell, a growing pattern and Rule 30 on half of all columns do not exclude an
eventually white centre, and the same machine has a column that never repeats.

Limits. For `K = 2` and `K = 6`, every `K` ticks act on these rows as Rule 90 with spacing `K`.
The laws are for this start only. From other rows, for example two black cells at `0` and `1`
with `K = 6`, nothing is proved here. Nothing here applies to Rule 30 itself.

Related work. S. Karmakar, "An Experiment with Some Rule 30 and Rule 150 Hybrid Non-linear
Cellular Automata for Cryptography"; J. Gravner and D. Griffeath, "The One-Dimensional Exactly 1
Cellular Automaton: Replication, Periodicity, and Chaos from Finite Seeds" (Rule 22).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SelfCopy
open Rule30Jen (rule EventuallyPeriodic)

/-- Rule 30 at the columns divisible by `K`, Rule 150 at the others, one black cell. -/
def mixed (K : Nat) : Nat → Int → Bool
  | 0, i => decide (i = 0)
  | t + 1, i =>
    if i % (K : Int) = 0 then rule (mixed K t (i - 1)) (mixed K t i) (mixed K t (i + 1))
    else xor (xor (mixed K t (i - 1)) (mixed K t i)) (mixed K t (i + 1))

/-- Rule 90 from one black cell. -/
def ninety : Nat → Int → Bool
  | 0, j => decide (j = 0)
  | n + 1, j => xor (ninety n (j - 1)) (ninety n (j + 1))

theorem ninety_parity (n : Nat) : ∀ j : Int, ninety n j = true → ((n : Int) + j) % 2 = 0 := by
  induction n with
  | zero => intro j h; simp [ninety] at h; omega
  | succ n ih =>
    intro j h
    rw [ninety] at h
    cases h1 : ninety n (j - 1) with
    | true => have := ih _ h1; omega
    | false =>
      cases h2 : ninety n (j + 1) with
      | true => have := ih _ h2; omega
      | false => rw [h1, h2] at h; cases h

theorem ninety_apart (n : Nat) (j : Int) : (ninety n j && ninety n (j + 1)) = false := by
  cases h1 : ninety n j with
  | false => rfl
  | true =>
    cases h2 : ninety n (j + 1) with
    | false => rfl
    | true =>
      have a := ninety_parity n j h1
      have b := ninety_parity n (j + 1) h2
      omega

theorem ninety_symm (n : Nat) : ∀ j : Int, ninety n (-j) = ninety n j := by
  induction n with
  | zero => intro j; simp [ninety]
  | succ n ih =>
    intro j
    rw [ninety, ninety, show -j - 1 = -(j + 1) by omega, show -j + 1 = -(j - 1) by omega, ih, ih,
      Bool.xor_comm]

theorem ninety_centre (n : Nat) : ninety (n + 1) 0 = false := by
  rw [ninety, show (0 : Int) - 1 = -(0 + 1) by omega, ninety_symm]; simp

/-! ### The two copying machines -/

/-- `u` lists, for every tick of a block, the black cells of one wave, moved right by `K`.
`val` is the cell at `K j + r` when the sources at `j` and `j + 1` have the colors `b`, `c`. -/
def val (u : List (List Nat)) (K : Nat) (b c : Bool) (s r : Nat) : Bool :=
  xor (b && (u.getD s []).contains (r + K)) (c && (u.getD s []).contains r)

/-- One update at `K j + r`, from the colors of the sources `j - 1`, `j`, `j + 1`, `j + 2`. -/
def next (u : List (List Nat)) (K : Nat) (a b c d : Bool) (s r : Nat) : Bool :=
  let l := if r = 0 then val u K a b s (K - 1) else val u K b c s (r - 1)
  let m := val u K b c s r
  let q := if r + 1 = K then val u K c d s 0 else val u K b c s (r + 1)
  if r = 0 then rule l m q else xor (xor l m) q

/-- The finite check behind a copying machine. -/
def Check (u : List (List Nat)) (K : Nat) : Prop :=
  (∀ r < K, ∀ b c : Bool, val u K b c 0 r = (b && decide (r = 0))) ∧
  ∀ s < K, ∀ r < K, ∀ a b c d : Bool, (a && b) = false → (b && c) = false → (c && d) = false →
    next u K a b c d s r = if s + 1 = K then (decide (r = 0) && xor a c) else val u K b c (s + 1) r

def waves2 : List (List Nat) := [[2], [1, 2, 3]]
def waves6 : List (List Nat) :=
  [[6], [5, 6, 7], [4, 8], [3, 4, 5, 7, 8, 9], [2, 4, 8, 10], [1, 2, 4, 5, 7, 8, 10, 11]]

theorem check2 : Check waves2 2 := by unfold Check; decide
set_option maxRecDepth 20000 in
theorem check6 : Check waves6 6 := by unfold Check; decide

theorem col_mod {K r : Nat} (hr : r < K) (j : Int) :
    ((r : Int) + K * j) % (K : Int) = 0 ↔ r = 0 := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Every cell of a copying machine. -/
theorem wave_law {u : List (List Nat)} {K : Nat} (hK : 0 < K) (ok : Check u K) (n : Nat) :
    ∀ s < K, ∀ r < K, ∀ j : Int,
      mixed K (K * n + s) ((r : Int) + K * j) = val u K (ninety n j) (ninety n (j + 1)) s r := by
  have inner (n : Nat)
      (start : ∀ r < K, ∀ j : Int,
        mixed K (K * n) ((r : Int) + K * j) = val u K (ninety n j) (ninety n (j + 1)) 0 r) :
      ∀ s < K, (∀ r < K, ∀ j : Int,
        mixed K (K * n + s) ((r : Int) + K * j) = val u K (ninety n j) (ninety n (j + 1)) s r) ∧
        ∀ r < K, ∀ j : Int, mixed K (K * n + s + 1) ((r : Int) + K * j) =
          next u K (ninety n (j - 1)) (ninety n j) (ninety n (j + 1)) (ninety n (j + 1 + 1)) s r := by
    have move (s : Nat) (h : ∀ r < K, ∀ j : Int,
        mixed K (K * n + s) ((r : Int) + K * j) = val u K (ninety n j) (ninety n (j + 1)) s r) :
        ∀ r < K, ∀ j : Int, mixed K (K * n + s + 1) ((r : Int) + K * j) =
          next u K (ninety n (j - 1)) (ninety n j) (ninety n (j + 1)) (ninety n (j + 1 + 1)) s r := by
      intro r hr j
      have back : (K : Int) * (j - 1) = K * j - K := by rw [Int.mul_sub, Int.mul_one]
      have forth : (K : Int) * (j + 1) = K * j + K := by rw [Int.mul_add, Int.mul_one]
      have left : mixed K (K * n + s) ((r : Int) + K * j - 1) =
          if r = 0 then val u K (ninety n (j - 1)) (ninety n j) s (K - 1)
          else val u K (ninety n j) (ninety n (j + 1)) s (r - 1) := by
        by_cases z : r = 0
        · rw [ite_eq_left z, show (r : Int) + K * j - 1 = ((K - 1 : Nat) : Int) + K * (j - 1) by omega,
            h _ (by omega), show j - 1 + 1 = j by omega]
        · rw [ite_eq_right z, show (r : Int) + K * j - 1 = ((r - 1 : Nat) : Int) + K * j by omega,
            h _ (by omega)]
      have right : mixed K (K * n + s) ((r : Int) + K * j + 1) =
          if r + 1 = K then val u K (ninety n (j + 1)) (ninety n (j + 1 + 1)) s 0
          else val u K (ninety n j) (ninety n (j + 1)) s (r + 1) := by
        by_cases z : r + 1 = K
        · rw [ite_eq_left z, show (r : Int) + K * j + 1 = ((0 : Nat) : Int) + K * (j + 1) by omega,
            h _ hK]
        · rw [ite_eq_right z, show (r : Int) + K * j + 1 = ((r + 1 : Nat) : Int) + K * j by omega,
            h _ (by omega)]
      rw [mixed, left, right, h r hr j]
      unfold next
      by_cases z : r = 0
      · rw [ite_eq_left ((col_mod hr j).2 z)]; simp only [z, ite_true]
      · have nz : ¬ ((r : Int) + K * j) % (K : Int) = 0 := fun e => z ((col_mod hr j).1 e)
        simp only [nz, z, ite_false]
    intro s hs
    induction s with
    | zero => exact ⟨start, move 0 start⟩
    | succ s ih =>
      have old := (ih (by omega)).2
      have now : ∀ r < K, ∀ j : Int, mixed K (K * n + (s + 1)) ((r : Int) + K * j) =
          val u K (ninety n j) (ninety n (j + 1)) (s + 1) r := by
        intro r hr j
        have e := ok.2 s (by omega) r hr _ _ _ (ninety n (j + 1 + 1))
          (by have := ninety_apart n (j - 1); rwa [show j - 1 + 1 = j by omega] at this)
          (ninety_apart n j) (ninety_apart n (j + 1))
        rw [← Nat.add_assoc, old r hr j, e, ite_eq_right (by omega)]
      exact ⟨now, move (s + 1) now⟩
  have start : ∀ r < K, ∀ j : Int,
      mixed K (K * n) ((r : Int) + K * j) = val u K (ninety n j) (ninety n (j + 1)) 0 r := by
    induction n with
    | zero =>
      intro r hr j
      rw [ok.1 r hr, Nat.mul_zero, mixed, ninety, ← Bool.decide_and]
      apply decide_eq_decide.2
      constructor
      · intro h
        have z := (col_mod hr j).1 (by rw [h]; simp)
        refine ⟨?_, z⟩
        subst z
        have : (K : Int) * j = 0 := by omega
        rcases Int.mul_eq_zero.1 this with h | h <;> omega
      · rintro ⟨rfl, rfl⟩; simp
    | succ n ih =>
      intro r hr j
      have e := ok.2 (K - 1) (by omega) r hr (ninety n (j - 1)) (ninety n j) (ninety n (j + 1))
        (ninety n (j + 1 + 1))
        (by have := ninety_apart n (j - 1); rwa [show j - 1 + 1 = j by omega] at this)
        (ninety_apart n j) (ninety_apart n (j + 1))
      rw [show K * (n + 1) = K * n + (K - 1) + 1 by rw [Nat.mul_succ]; omega,
        (inner n ih (K - 1) (by omega)).2 r hr j, e, ite_eq_left (by omega), ok.1 r hr, ninety,
        Bool.and_comm]
  intro s hs
  exact (inner n start s hs).1

theorem copy_of_check {u : List (List Nat)} {K : Nat} (hK : 0 < K) (ok : Check u K) (i : Int) :
    mixed K K i = decide (i = -(K : Int) ∨ i = K) := by
  have split : i = ((i % K).toNat : Int) + K * (i / K) := by
    have a := Int.emod_nonneg i (show (K : Int) ≠ 0 by omega)
    have b := Int.emod_add_mul_ediv i K
    omega
  have hr : (i % K).toNat < K := by
    have a := Int.emod_nonneg i (show (K : Int) ≠ 0 by omega)
    have b := Int.emod_lt_of_pos i (show (0 : Int) < K by omega)
    omega
  generalize (i % K).toNat = r at split hr
  generalize i / (K : Int) = j at split
  subst split
  have h := wave_law hK ok 1 0 hK r hr j
  rw [Nat.mul_one, Nat.add_zero] at h
  rw [h, ok.1 r hr]
  have one : ninety 1 j = decide (j = -1 ∨ j = 1) := by
    simp only [ninety]
    by_cases p : j = 1
    · subst p; decide
    · by_cases q : j = -1
      · subst q; decide
      · simp [p, q]; omega
  rw [one, ← Bool.decide_and]
  apply decide_eq_decide.2
  constructor
  · rintro ⟨rfl | rfl, rfl⟩
    · left; omega
    · right; omega
  · intro h
    have z := (col_mod hr j).1 (by
      rcases h with h | h <;> rw [h]
      · exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.2 (Int.dvd_refl _))
      · exact Int.emod_self)
    subst z
    refine ⟨?_, rfl⟩
    rcases h with h | h
    · left
      have : (K : Int) * (j + 1) = 0 := by rw [Int.mul_add, Int.mul_one]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega
    · right
      have : (K : Int) * (j - 1) = 0 := by rw [Int.mul_sub, Int.mul_one]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega

theorem white_of_check {u : List (List Nat)} {K : Nat} (hK : 0 < K) (ok : Check u K)
    (side : ∀ s < K, (u.getD s []).contains 0 = false)
    (first : ∀ s < K, 2 ≤ s → (u.getD s []).contains K = false)
    (t : Nat) (ht : 2 ≤ t) : mixed K t 0 = false := by
  have h := wave_law hK ok (t / K) (t % K) (Nat.mod_lt _ hK) 0 hK 0
  rw [Nat.div_add_mod, show ((0 : Nat) : Int) + K * 0 = 0 by simp] at h
  rw [h, val, side _ (Nat.mod_lt _ hK), Bool.and_false, Bool.xor_false, Nat.zero_add]
  rcases Nat.eq_zero_or_pos (t / K) with z | z
  · have small : t % K = t := by
      have := Nat.div_add_mod t K
      rwa [z, Nat.mul_zero, Nat.zero_add] at this
    rw [first _ (Nat.mod_lt _ hK) (by omega), Bool.and_false]
  · obtain ⟨m, hm⟩ : ∃ m, t / K = m + 1 := ⟨t / K - 1, by omega⟩
    rw [hm, ninety_centre, Bool.false_and]

/-- For `K = 2` and `K = 6` the centre is white from tick 2 on. -/
theorem centre_white {K : Nat} (hK : K = 2 ∨ K = 6) (t : Nat) (ht : 2 ≤ t) :
    mixed K t 0 = false := by
  rcases hK with rfl | rfl
  · exact white_of_check (by decide) check2 (by decide) (by decide) t ht
  · exact white_of_check (by decide) check6 (by decide) (by decide) t ht

/-! ### No other spacing copies -/

theorem outside (K t : Nat) : ∀ i : Int, i < -(t : Int) ∨ (t : Int) < i → mixed K t i = false := by
  induction t with
  | zero => intro i h; have : i ≠ 0 := by omega
            simp [mixed, this]
  | succ t ih =>
    intro i h
    rw [mixed, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    simp [rule]

theorem symm_early (K : Nat) (t : Nat) (ht : t ≤ K) : ∀ i : Int, mixed K t (-i) = mixed K t i := by
  induction t with
  | zero => intro i; simp [mixed]
  | succ t ih =>
    intro i
    have h := ih (by omega)
    have l : mixed K t (-i - 1) = mixed K t (i + 1) := by rw [← h (i + 1)]; congr 1; omega
    have r : mixed K t (-i + 1) = mixed K t (i - 1) := by rw [← h (i - 1)]; congr 1; omega
    rw [mixed, mixed, l, r, h i]
    by_cases z : i % (K : Int) = 0
    · have z' : -i % (K : Int) = 0 :=
        Int.emod_eq_zero_of_dvd (Int.dvd_neg.2 (Int.dvd_of_emod_eq_zero z))
      rw [ite_eq_left z, ite_eq_left z']
      by_cases o : i = 0
      · subst o
        rw [show (0 : Int) - 1 = -(0 + 1) by omega, h]
      · have w : mixed K t i = false := by
          apply outside
          obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero z
          have : c ≠ 0 := by rintro rfl; simp at hc; exact o hc
          rcases Int.lt_or_gt_of_ne this with n | n
          · have := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show (0 : Int) ≤ K by omega)
            omega
          · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show (0 : Int) ≤ K by omega)
            omega
        rw [w]; simp [rule, Bool.xor_comm]
    · have z' : ¬ -i % (K : Int) = 0 := fun e =>
        z (Int.emod_eq_zero_of_dvd (Int.dvd_neg.1 (Int.dvd_of_emod_eq_zero e)))
      rw [ite_eq_right z, ite_eq_right z']
      cases mixed K t (i - 1) <;> cases mixed K t i <;> cases mixed K t (i + 1) <;> rfl

/-- Up to tick `K`, a black cell at a Rule 30 column is the centre one. -/
theorem early_gate {K t : Nat} (ht : t < K) {i : Int} (z : i % (K : Int) = 0) (o : i ≠ 0) :
    mixed K t i = false := by
  apply outside
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero z
  have : c ≠ 0 := by rintro rfl; simp at hc; exact o hc
  rcases Int.lt_or_gt_of_ne this with n | n
  · have := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show (0 : Int) ≤ K by omega)
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show (0 : Int) ≤ K by omega)
    omega

theorem early_centre {K : Nat} (t : Nat) (h2 : 2 ≤ t) (ht : t ≤ K) : mixed K t 0 = false := by
  induction t with
  | zero => omega
  | succ t ih =>
    have sym : mixed K t (0 - 1) = mixed K t (0 + 1) := by
      rw [← symm_early K t (by omega) (0 + 1)]; rfl
    rw [mixed, sym, ite_eq_left (by simp)]
    by_cases two : 2 ≤ t
    · rw [ih two (by omega)]; simp [rule]
    · obtain rfl : t = 1 := by omega
      have m : ¬ (1 : Int) % (K : Int) = 0 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; decide
      simp [mixed, rule, m]

/-- From tick 2 to tick `K` the machine is Rule 150. -/
theorem early_step {K t : Nat} (h2 : 2 ≤ t) (ht : t < K) (i : Int) :
    mixed K (t + 1) i = xor (xor (mixed K t (i - 1)) (mixed K t i)) (mixed K t (i + 1)) := by
  rw [mixed]
  by_cases z : i % (K : Int) = 0
  · have w : mixed K t i = false := by
      by_cases o : i = 0
      · rw [o]; exact early_centre t h2 (by omega)
      · exact early_gate ht z o
    rw [ite_eq_left z, w]; simp [rule]
  · rw [ite_eq_right z]

/-- The 13 cells at the left edge, `n` ticks after tick 2, as a binary number. -/
def edge : Nat → Nat
  | 0 => 17
  | n + 1 => (edge n ^^^ edge n <<< 1 ^^^ edge n <<< 2) % 2 ^ 13

theorem edge_period (n : Nat) : edge n = edge (n % 16) := by
  have h : ∀ n, edge (n + 16) = edge n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [show n + 1 + 16 = n + 16 + 1 by omega, edge, ih, edge]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : n < 16
    · rw [Nat.mod_eq_of_lt c]
    · have := h (n - 16)
      rw [show n - 16 + 16 = n by omega] at this
      rw [this, ih (n - 16) (by omega), Nat.mod_eq_sub_mod (by omega : n ≥ 16)]

theorem edge_law {K : Nat} (n : Nat) (hn : n + 2 ≤ K) :
    ∀ d : Nat, d < 13 → mixed K (n + 2) ((d : Int) - ((n + 2 : Nat) : Int)) = (edge n).testBit d := by
  induction n with
  | zero =>
    have one : ∀ i : Int, mixed K 1 i = decide (-1 ≤ i ∧ i ≤ 1) := by
      intro i
      by_cases a : i < -1 ∨ 1 < i
      · rw [outside K 1 i (by omega)]; simp; omega
      · have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
        have m : ¬ (1 : Int) % (K : Int) = 0 := by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; decide
        have m' : ¬ (-1 : Int) % (K : Int) = 0 := fun e =>
          m (Int.emod_eq_zero_of_dvd (Int.dvd_neg.1 (Int.dvd_of_emod_eq_zero e)))
        rcases this with rfl | rfl | rfl <;> simp [mixed, rule, m, m']
    have two : ∀ i : Int, i ≠ 0 → mixed K 2 i =
        xor (xor (decide (-1 ≤ i - 1 ∧ i - 1 ≤ 1)) (decide (-1 ≤ i ∧ i ≤ 1)))
          (decide (-1 ≤ i + 1 ∧ i + 1 ≤ 1)) := by
      intro i o
      rw [mixed, one, one, one]
      by_cases z : i % (K : Int) = 0
      · have w := early_gate (t := 1) (by omega) z o
        rw [one] at w
        rw [ite_eq_left z, w]; simp [rule]
      · rw [ite_eq_right z]
    intro d hd
    by_cases o : d = 2
    · subst o
      have := early_centre (K := K) 2 (by omega) (by omega)
      exact this.trans (by decide)
    · rw [show (0 + 2 : Nat) = 2 from rfl, two _ (by omega)]
      have all : ∀ d : Nat, d < 13 → d ≠ 2 →
          xor (xor (decide (-1 ≤ (d : Int) - ((2 : Nat) : Int) - 1 ∧ (d : Int) - ((2 : Nat) : Int) - 1 ≤ 1))
            (decide (-1 ≤ (d : Int) - ((2 : Nat) : Int) ∧ (d : Int) - ((2 : Nat) : Int) ≤ 1)))
            (decide (-1 ≤ (d : Int) - ((2 : Nat) : Int) + 1 ∧ (d : Int) - ((2 : Nat) : Int) + 1 ≤ 1)) =
          (edge 0).testBit d := by decide
      exact all d hd o
  | succ n ih =>
    intro d hd
    have h := ih (by omega)
    rw [show n + 1 + 2 = n + 2 + 1 by omega, early_step (by omega) (by omega), edge,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft,
      Nat.testBit_shiftLeft, decide_eq_true hd, Bool.true_and,
      show (d : Int) - ((n + 2 + 1 : Nat) : Int) + 1 = (d : Int) - ((n + 2 : Nat) : Int) by omega, h d hd]
    have b : mixed K (n + 2) ((d : Int) - ((n + 2 + 1 : Nat) : Int)) =
        (decide (d ≥ 1) && (edge n).testBit (d - 1)) := by
      by_cases c : 1 ≤ d
      · rw [show (d : Int) - ((n + 2 + 1 : Nat) : Int) = ((d - 1 : Nat) : Int) - ((n + 2 : Nat) : Int) by omega,
          h _ (by omega)]; simp [c]
      · rw [outside _ _ _ (by omega)]; simp [c]
    have a : mixed K (n + 2) ((d : Int) - ((n + 2 + 1 : Nat) : Int) - 1) =
        (decide (d ≥ 2) && (edge n).testBit (d - 2)) := by
      by_cases c : 2 ≤ d
      · rw [show (d : Int) - ((n + 2 + 1 : Nat) : Int) - 1 = ((d - 2 : Nat) : Int) - ((n + 2 : Nat) : Int) by omega,
          h _ (by omega)]; simp [c]
      · rw [outside _ _ _ (by omega)]; simp [c]
    rw [a, b]
    cases (edge n).testBit d <;> cases (decide (d ≥ 1) && (edge n).testBit (d - 1)) <;>
      cases (decide (d ≥ 2) && (edge n).testBit (d - 2)) <;> rfl

/-- In each of the 16 phases some cell shows that the row is no copy. -/
theorem edge_black : ∀ m < 16, ∃ d < 13, 0 < d ∧ (edge m).testBit d = true ∧
    (d < 2 * (m + 2) ∨ m = 0 ∨ m = 4) := by decide

/-- **One black cell copies itself exactly for the spacings 2 and 6.** -/
theorem copy_iff {K : Nat} (hK : 0 < K) :
    (∀ i : Int, mixed K K i = decide (i = -(K : Int) ∨ i = K)) ↔ K = 2 ∨ K = 6 := by
  constructor
  · intro h
    by_cases one : K = 1
    · subst one
      exact absurd (h 0) (by decide)
    · obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
      obtain ⟨d, hd, pos, black, room⟩ := edge_black (n % 16) (Nat.mod_lt _ (by decide))
      have e := edge_law n (Nat.le_refl _) d hd
      rw [h, edge_period, black] at e
      have := of_decide_eq_true e
      omega
  · rintro (rfl | rfl)
    · exact copy_of_check (by decide) check2
    · exact copy_of_check (by decide) check6

/-! ### A column that never repeats -/

theorem ninety_double (n : Nat) : ∀ j : Int, ninety (2 * n) (2 * j) = ninety n j := by
  induction n with
  | zero => intro j; simp only [ninety]; apply decide_eq_decide.2; omega
  | succ n ih =>
    intro j
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, ninety, ninety, ninety, ninety,
      show 2 * j - 1 - 1 = 2 * (j - 1) by omega, show 2 * j - 1 + 1 = 2 * j by omega,
      show 2 * j + 1 - 1 = 2 * j by omega, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, ih, ih, ih]
    cases ninety n (j - 1) <;> cases ninety n j <;> cases ninety n (j + 1) <;> rfl

theorem ninety_side (n : Nat) : ninety n (-1) = true ↔ ∃ k, 0 < k ∧ n + 1 = 2 ^ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rcases hm with rfl | rfl
    · constructor
      · intro h; have := ninety_parity _ _ h; omega
      · rintro ⟨k, pos, hk⟩
        obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        rw [Nat.pow_succ] at hk; omega
    · rw [ninety, show (-1 : Int) - 1 = 2 * (-1) by omega, show (-1 : Int) + 1 = 2 * 0 by omega,
        ninety_double, ninety_double]
      rcases m with _ | m
      · simp only [ninety]
        exact ⟨fun _ => ⟨1, by decide, by decide⟩, fun _ => by decide⟩
      · rw [ninety_centre, Bool.xor_false, ih (m + 1) (by omega)]
        constructor
        · rintro ⟨k, _, hk⟩; exact ⟨k + 1, by omega, by rw [Nat.pow_succ]; omega⟩
        · rintro ⟨k, pos, hk⟩
          obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
          rw [Nat.pow_succ] at hk
          refine ⟨l, ?_, by omega⟩
          rcases l with _ | l
          · simp at hk
          · omega

/-- For `K = 2` the column at `-2` is black at `2 n` and `2 n + 1` with `n + 1 = 2 ^ k`, `k ≥ 1`. -/
theorem column_iff (t : Nat) :
    mixed 2 t (-2) = true ↔ ∃ k, 0 < k ∧ t / 2 + 1 = 2 ^ k := by
  have h := wave_law (by decide) check2 (t / 2) (t % 2) (Nat.mod_lt _ (by decide)) 0 (by decide) (-1)
  rw [Nat.div_add_mod, show ((0 : Nat) : Int) + ((2 : Nat) : Int) * (-1) = -2 by decide] at h
  have shape : ∀ s < 2, ∀ b c : Bool, val waves2 2 b c s 0 = b := by decide
  rw [h, shape _ (Nat.mod_lt _ (by decide)), ninety_side]

/-- For `K = 2` the column at `-2` is not eventually periodic, although the centre is
white from tick 2 on. -/
theorem column_not_periodic : ¬ EventuallyPeriodic (fun t => mixed 2 t (-2)) := by
  rintro ⟨T, p, hp, h⟩
  have large : T + p + 1 < 2 ^ (T + p + 1) := Nat.lt_two_pow_self
  have black := (column_iff (2 * (2 ^ (T + p + 1) - 1) + 1)).2 ⟨T + p + 1, by omega, by omega⟩
  have again := h (2 * (2 ^ (T + p + 1) - 1) + 1) (by omega)
  simp only at again
  rw [black] at again
  obtain ⟨j, _, hj⟩ := (column_iff _).1 again
  have lo : T + p + 1 < j := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
  have hi : j < T + p + 1 + 1 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by rw [Nat.pow_succ 2 (T + p + 1)]; omega)
  omega

end Ruliology.CellularAutomata.Rule30SelfCopy
