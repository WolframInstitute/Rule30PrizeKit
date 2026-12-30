module

public import Ruliology.CellularAutomata.Rule30SingleRowComplexity

/-!
# Rule 30 on every `K`-th column, Rule 150 on the others

`mixed K x` uses Rule 30 at the columns divisible by `K` and Rule 150 (the XOR of all three
cells) at the others, from the row `x`.

* `six_copies`: **for `K = 6`, every row that is black only at multiples of 6 is copied by
  Rule 90**: after `6 n` ticks the row is `n` ticks of Rule 90 on the sources, at spacing 6.
  `six_centre` gives the centre at every tick.
* `two_copies`: the same for `K = 2`, if all black cells lie in one class modulo 4.
* `copies_iff`: only for `K = 6` is every row at the multiples of `K` copied.
* `copy_iff`: one black cell is copied to `-K` and `K` if and only if `K = 2` or `K = 6`.
* `centre_white`: from one black cell the centre is then white from tick 2 on.
* `column_iff`, `column_not_periodic`: for `K = 2` and one black cell, the column at `-2` is black
  exactly at the ticks `2 n` and `2 n + 1` with `n + 1 = 2 ^ k`, `k ≥ 1`, and never repeats.

The last part is a mixture of Rules 30 and 90 on a checkerboard (`board`). It is Rule 90 too:
where a Rule 30 cell has a black right neighbour, the cell itself is black already, so the OR
gives the colour of the cell alone. From one black cell its centre is the column `-1` of Rule 90
(`board_centre`) and is not eventually periodic (`board_not_periodic`).

So one black cell, a growing pattern and Rule 30 on half of all columns do not exclude an
eventually white centre, and the same machine has a column that never repeats.

Limits. All these patterns are Rule 90 in disguise. From other rows, for example two black cells
at `0` and `1` with `K = 6`, nothing is proved here. Nothing here applies to Rule 30 itself.

Credit. The law for every row at spacing 6 and the short proof for the checkerboard are due to
the review by @sw1sh.

Related work. S. Karmakar, "An Experiment with Some Rule 30 and Rule 150 Hybrid Non-linear
Cellular Automata for Cryptography"; J. Gravner and D. Griffeath, "The One-Dimensional Exactly 1
Cellular Automaton: Replication, Periodicity, and Chaos from Finite Seeds" (Rule 22).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SelfCopy
open Rule30Jen (rule EventuallyPeriodic)
open Rule30SingleRowComplexity (r90Cell interleave row60_even row90_interleaved)

/-- Rule 30 at the columns divisible by `K`, Rule 150 at the others, from the row `x`. -/
def mixed (K : Nat) (x : Int → Bool) : Nat → Int → Bool
  | 0, i => x i
  | t + 1, i =>
    if i % (K : Int) = 0 then rule (mixed K x t (i - 1)) (mixed K x t i) (mixed K x t (i + 1))
    else xor (xor (mixed K x t (i - 1)) (mixed K x t i)) (mixed K x t (i + 1))

/-- Rule 90 from the row `s`. -/
def ninety (s : Int → Bool) : Nat → Int → Bool
  | 0, j => s j
  | n + 1, j => xor (ninety s n (j - 1)) (ninety s n (j + 1))

/-- One black cell. -/
def seed (i : Int) : Bool := decide (i = 0)

/-! ### Rule 90 from one black cell -/

theorem ninety_seed (n : Nat) : ∀ j : Int, ninety seed n j = r90Cell n j := by
  induction n with
  | zero => intro j; by_cases h : j = 0 <;> simp [ninety, seed, r90Cell, h]
  | succ n ih => intro j; rw [ninety, r90Cell, ih, ih]

theorem r90_outside (t : Nat) :
    ∀ i : Int, i < -(t : Int) ∨ (t : Int) < i → r90Cell t i = false := by
  induction t with
  | zero => intro i h; simp [r90Cell]; omega
  | succ t ih => intro i h; rw [r90Cell, ih _ (by omega), ih _ (by omega)]; rfl

theorem r90_odd {t : Nat} {i : Int} (h : (t + i) % 2 ≠ 0) : r90Cell t i = false := by
  have e := row90_interleaved t (i + t)
  rw [show i + t - (t : Int) = i by omega] at e
  rw [e, interleave, ite_eq_right (by omega)]

theorem r90_double (n : Nat) (j : Int) : r90Cell (2 * n) (2 * j) = r90Cell n j := by
  have a := row90_interleaved (2 * n) (2 * (j + n))
  have b := row90_interleaved n (j + n)
  rw [show 2 * (j + n) - ((2 * n : Nat) : Int) = 2 * j by omega, interleave, ite_eq_left (by omega),
    show 2 * (j + (n : Int)) / 2 = j + n by omega, row60_even] at a
  rw [show j + n - (n : Int) = j by omega] at b
  rw [a, b]

theorem r90_zero (n : Nat) : r90Cell (n + 1) 0 = false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % 2 = 0
    · exact r90_odd (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, show (0 : Int) = 2 * 0 by rfl, r90_double]
      exact ih m (by omega)

theorem r90_side (n : Nat) : r90Cell n (-1) = true ↔ ∃ k, 0 < k ∧ n + 1 = 2 ^ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rcases hm with rfl | rfl
    · constructor
      · intro h; rw [r90_odd (by omega)] at h; cases h
      · rintro ⟨k, pos, hk⟩
        obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        rw [Nat.pow_succ] at hk; omega
    · rw [r90Cell, show (-1 : Int) - 1 = 2 * (-1) by omega, show (-1 : Int) + 1 = 2 * 0 by omega,
        r90_double, r90_double]
      rcases m with _ | m
      · exact ⟨fun _ => ⟨1, by decide, by decide⟩, fun _ => by decide⟩
      · rw [r90_zero, Bool.xor_false, ih (m + 1) (by omega)]
        constructor
        · rintro ⟨k, _, hk⟩; exact ⟨k + 1, by omega, by rw [Nat.pow_succ]; omega⟩
        · rintro ⟨k, pos, hk⟩
          obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
          rw [Nat.pow_succ] at hk
          refine ⟨l, ?_, by omega⟩
          rcases l with _ | l
          · simp at hk
          · omega

/-- The column `-1` of Rule 90 never repeats. Both machines below use this one fact. -/
theorem r90_side_not_periodic : ¬ EventuallyPeriodic fun n => r90Cell n (-1) := by
  rintro ⟨T, p, hp, h⟩
  have large : T + p + 1 < 2 ^ (T + p + 1) := Nat.lt_two_pow_self
  have again := h (2 ^ (T + p + 1) - 1) (by omega)
  simp only at again
  rw [(r90_side (2 ^ (T + p + 1) - 1)).2 ⟨T + p + 1, by omega, by omega⟩] at again
  obtain ⟨j, _, hj⟩ := (r90_side _).1 again
  have lo : T + p + 1 < j := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
  have hi : j < T + p + 1 + 1 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by rw [Nat.pow_succ 2 (T + p + 1)]; omega)
  omega

/-! ### Copying -/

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

/-- The finite check behind a copying machine. `ok` is what it asks of neighbouring sources. -/
def Check (u : List (List Nat)) (K : Nat) (ok : Bool → Bool → Bool) : Prop :=
  (∀ r < K, ∀ b c : Bool, val u K b c 0 r = (b && decide (r = 0))) ∧
  ∀ s < K, ∀ r < K, ∀ a b c d : Bool, ok a b = true → ok b c = true → ok c d = true →
    next u K a b c d s r = if s + 1 = K then (decide (r = 0) && xor a c) else val u K b c (s + 1) r

def waves2 : List (List Nat) := [[2], [1, 2, 3]]
def waves6 : List (List Nat) :=
  [[6], [5, 6, 7], [4, 8], [3, 4, 5, 7, 8, 9], [2, 4, 8, 10], [1, 2, 4, 5, 7, 8, 10, 11]]

/-- For `K = 2` two neighbouring sources are not allowed. -/
theorem check2 : Check waves2 2 (fun a b => !(a && b)) := by unfold Check; decide
set_option maxRecDepth 20000 in
/-- For `K = 6` there is no condition on the sources. -/
theorem check6 : Check waves6 6 (fun _ _ => true) := by unfold Check; decide

theorem col_mod {K r : Nat} (hr : r < K) (j : Int) :
    ((r : Int) + K * j) % (K : Int) = 0 ↔ r = 0 := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Every cell of a copying machine. -/
theorem wave_law {u : List (List Nat)} {K : Nat} {good : Bool → Bool → Bool} (hK : 0 < K)
    (ok : Check u K good) {x s₀ : Int → Bool}
    (first : ∀ r < K, ∀ j : Int, x ((r : Int) + K * j) = (s₀ j && decide (r = 0)))
    (apart : ∀ n j, good (ninety s₀ n j) (ninety s₀ n (j + 1)) = true) (n : Nat) :
    ∀ s < K, ∀ r < K, ∀ j : Int,
      mixed K x (K * n + s) ((r : Int) + K * j) = val u K (ninety s₀ n j) (ninety s₀ n (j + 1)) s r := by
  have inner (n : Nat)
      (start : ∀ r < K, ∀ j : Int,
        mixed K x (K * n) ((r : Int) + K * j) = val u K (ninety s₀ n j) (ninety s₀ n (j + 1)) 0 r) :
      ∀ s < K, (∀ r < K, ∀ j : Int,
        mixed K x (K * n + s) ((r : Int) + K * j) = val u K (ninety s₀ n j) (ninety s₀ n (j + 1)) s r) ∧
        ∀ r < K, ∀ j : Int, mixed K x (K * n + s + 1) ((r : Int) + K * j) =
          next u K (ninety s₀ n (j - 1)) (ninety s₀ n j) (ninety s₀ n (j + 1)) (ninety s₀ n (j + 1 + 1)) s r := by
    have move (s : Nat) (h : ∀ r < K, ∀ j : Int,
        mixed K x (K * n + s) ((r : Int) + K * j) = val u K (ninety s₀ n j) (ninety s₀ n (j + 1)) s r) :
        ∀ r < K, ∀ j : Int, mixed K x (K * n + s + 1) ((r : Int) + K * j) =
          next u K (ninety s₀ n (j - 1)) (ninety s₀ n j) (ninety s₀ n (j + 1)) (ninety s₀ n (j + 1 + 1)) s r := by
      intro r hr j
      have back : (K : Int) * (j - 1) = K * j - K := by rw [Int.mul_sub, Int.mul_one]
      have forth : (K : Int) * (j + 1) = K * j + K := by rw [Int.mul_add, Int.mul_one]
      have left : mixed K x (K * n + s) ((r : Int) + K * j - 1) =
          if r = 0 then val u K (ninety s₀ n (j - 1)) (ninety s₀ n j) s (K - 1)
          else val u K (ninety s₀ n j) (ninety s₀ n (j + 1)) s (r - 1) := by
        by_cases z : r = 0
        · rw [ite_eq_left z, show (r : Int) + K * j - 1 = ((K - 1 : Nat) : Int) + K * (j - 1) by omega,
            h _ (by omega), show j - 1 + 1 = j by omega]
        · rw [ite_eq_right z, show (r : Int) + K * j - 1 = ((r - 1 : Nat) : Int) + K * j by omega,
            h _ (by omega)]
      have right : mixed K x (K * n + s) ((r : Int) + K * j + 1) =
          if r + 1 = K then val u K (ninety s₀ n (j + 1)) (ninety s₀ n (j + 1 + 1)) s 0
          else val u K (ninety s₀ n j) (ninety s₀ n (j + 1)) s (r + 1) := by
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
      have now : ∀ r < K, ∀ j : Int, mixed K x (K * n + (s + 1)) ((r : Int) + K * j) =
          val u K (ninety s₀ n j) (ninety s₀ n (j + 1)) (s + 1) r := by
        intro r hr j
        have e := ok.2 s (by omega) r hr _ _ _ (ninety s₀ n (j + 1 + 1))
          (by have := apart n (j - 1); rwa [show j - 1 + 1 = j by omega] at this)
          (apart n j) (apart n (j + 1))
        rw [← Nat.add_assoc, old r hr j, e, ite_eq_right (by omega)]
      exact ⟨now, move (s + 1) now⟩
  have start : ∀ r < K, ∀ j : Int,
      mixed K x (K * n) ((r : Int) + K * j) = val u K (ninety s₀ n j) (ninety s₀ n (j + 1)) 0 r := by
    induction n with
    | zero => intro r hr j; rw [ok.1 r hr, Nat.mul_zero, mixed, first r hr, ninety]
    | succ n ih =>
      intro r hr j
      have e := ok.2 (K - 1) (by omega) r hr (ninety s₀ n (j - 1)) (ninety s₀ n j) (ninety s₀ n (j + 1))
        (ninety s₀ n (j + 1 + 1))
        (by have := apart n (j - 1); rwa [show j - 1 + 1 = j by omega] at this)
        (apart n j) (apart n (j + 1))
      rw [show K * (n + 1) = K * n + (K - 1) + 1 by rw [Nat.mul_succ]; omega,
        (inner n ih (K - 1) (by omega)).2 r hr j, e, ite_eq_left (by omega), ok.1 r hr, ninety,
        Bool.and_comm]
  intro s hs
  exact (inner n start s hs).1

/-- A place written as `r + K j`. -/
theorem place {K : Nat} (hK : 0 < K) (i : Int) :
    ∃ r < K, i = (r : Int) + K * (i / K) ∧ (r = 0 ↔ i % (K : Int) = 0) := by
  have a := Int.emod_nonneg i (show (K : Int) ≠ 0 by omega)
  have b := Int.emod_lt_of_pos i (show (0 : Int) < K by omega)
  have c := Int.emod_add_mul_ediv i K
  exact ⟨(i % K).toNat, by omega, by omega, by omega⟩

theorem first_row {K : Nat} {x : Int → Bool} (h : ∀ i : Int, i % (K : Int) ≠ 0 → x i = false) :
    ∀ r < K, ∀ j : Int, x ((r : Int) + K * j) = (x (K * j) && decide (r = 0)) := by
  intro r hr j
  by_cases z : r = 0
  · subst z; simp
  · rw [h _ fun e => z ((col_mod hr j).1 e)]; simp [z]

theorem copies_of_check {u : List (List Nat)} {K : Nat} {good : Bool → Bool → Bool} (hK : 0 < K)
    (ok : Check u K good) {x : Int → Bool} (h : ∀ i : Int, i % (K : Int) ≠ 0 → x i = false)
    (apart : ∀ n j, good (ninety (fun j => x (K * j)) n j) (ninety (fun j => x (K * j)) n (j + 1)) = true)
    (n : Nat) (i : Int) :
    mixed K x (K * n) i = (decide (i % (K : Int) = 0) && ninety (fun j => x (K * j)) n (i / K)) := by
  obtain ⟨r, hr, e, z⟩ := place hK i
  have w := wave_law hK ok (first_row h) apart n 0 hK r hr (i / K)
  rw [← e, Nat.add_zero, ok.1 r hr] at w
  rw [w, Bool.and_comm, decide_eq_decide.2 z]

/-- **Spacing 6: Rule 90 copies every row that is black only at multiples of 6.** -/
theorem six_copies {x : Int → Bool} (h : ∀ i : Int, i % 6 ≠ 0 → x i = false) (n : Nat) (i : Int) :
    mixed 6 x (6 * n) i = (decide (i % 6 = 0) && ninety (fun j => x (6 * j)) n (i / 6)) :=
  copies_of_check (K := 6) (by decide) check6 h (fun _ _ => rfl) n i

/-- The centre for spacing 6: that of Rule 90 at the ticks `6 n` and `6 n + 1`, else white. -/
theorem six_centre {x : Int → Bool} (h : ∀ i : Int, i % 6 ≠ 0 → x i = false) (n t : Nat) (ht : t < 6) :
    mixed 6 x (6 * n + t) 0 = (decide (t < 2) && ninety (fun j => x (6 * j)) n 0) := by
  have w := wave_law (K := 6) (by decide) check6 (first_row h) (fun _ _ => rfl) n t ht 0 (by decide) 0
  have shape : ∀ t < 6, ∀ b c : Bool, val waves6 6 b c t 0 = (decide (t < 2) && b) := by decide
  rw [shape t ht] at w
  exact w

theorem ninety_class {s : Int → Bool} {c : Int} (h : ∀ j, s j = true → (j - c) % 2 = 0) (n : Nat) :
    ∀ j : Int, ninety s n j = true → (n + j - c) % 2 = 0 := by
  induction n with
  | zero => intro j e; have := h j e; omega
  | succ n ih =>
    intro j e
    rw [ninety] at e
    cases h1 : ninety s n (j - 1) with
    | true => have := ih _ h1; omega
    | false =>
      cases h2 : ninety s n (j + 1) with
      | true => have := ih _ h2; omega
      | false => rw [h1, h2] at e; cases e

theorem ninety_apart {s : Int → Bool} {c : Int} (h : ∀ j, s j = true → (j - c) % 2 = 0) (n : Nat)
    (j : Int) : (!(ninety s n j && ninety s n (j + 1))) = true := by
  cases h1 : ninety s n j with
  | false => rfl
  | true =>
    cases h2 : ninety s n (j + 1) with
    | false => rfl
    | true =>
      have a := ninety_class h n j h1
      have b := ninety_class h n (j + 1) h2
      omega

/-- Spacing 2: the same if all black cells are at `2 c` modulo 4. -/
theorem two_copies {x : Int → Bool} (c : Int) (h : ∀ i, x i = true → (i - 2 * c) % 4 = 0) (n : Nat)
    (i : Int) : mixed 2 x (2 * n) i = (decide (i % 2 = 0) && ninety (fun j => x (2 * j)) n (i / 2)) := by
  refine copies_of_check (K := 2) (by decide) check2 (fun i z => ?_)
    (ninety_apart (c := c) fun j e => ?_) n i
  · cases e : x i with
    | false => rfl
    | true => have := h i e; omega
  · have := h _ e; omega

theorem seed_row (K : Nat) : ∀ i : Int, i % (K : Int) ≠ 0 → seed i = false := by
  intro i h; exact decide_eq_false fun e => h (by rw [e]; exact Int.zero_emod _)

theorem seed_sources {K : Nat} (hK : 0 < K) : (fun j : Int => seed (K * j)) = seed := by
  funext j
  apply decide_eq_decide.2
  constructor
  · intro h; rcases Int.mul_eq_zero.1 h with h | h <;> omega
  · intro h; rw [h, Int.mul_zero]

/-- One black cell, copied once. -/
theorem copy_shape {K : Nat} (hK : 0 < K) (i : Int) :
    (decide (i % (K : Int) = 0) && ninety seed 1 (i / K)) = decide (i = -(K : Int) ∨ i = K) := by
  have one : ∀ j : Int, ninety seed 1 j = decide (j = -1 ∨ j = 1) := by
    intro j
    rw [ninety, ninety, ninety, seed, seed]
    by_cases p : j = 1
    · subst p; decide
    · by_cases q : j = -1
      · subst q; decide
      · simp [p, q]; omega
  rw [one, ← Bool.decide_and]
  apply decide_eq_decide.2
  have c := Int.emod_add_mul_ediv i K
  constructor
  · rintro ⟨z, h | h⟩ <;> rw [z, h] at c <;> omega
  · rintro (h | h)
    · have z : i % (K : Int) = 0 := by rw [h]; exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.2 (Int.dvd_refl _))
      refine ⟨z, .inl ?_⟩
      have : (K : Int) * (i / K + 1) = 0 := by rw [Int.mul_add, Int.mul_one]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega
    · have z : i % (K : Int) = 0 := by rw [h]; exact Int.emod_self
      refine ⟨z, .inr ?_⟩
      have : (K : Int) * (i / K - 1) = 0 := by rw [Int.mul_sub, Int.mul_one]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega

theorem seed_two : ∀ i : Int, seed i = true → (i - 2 * 0) % 4 = 0 := by
  intro i h; have := of_decide_eq_true h; omega

/-- From one black cell, for `K = 2` and `K = 6`, the centre is white from tick 2 on. -/
theorem centre_white {K : Nat} (hK : K = 2 ∨ K = 6) (t : Nat) (ht : 2 ≤ t) :
    mixed K seed t 0 = false := by
  rcases hK with rfl | rfl
  · have w := wave_law (K := 2) (by decide) check2 (first_row (seed_row 2))
      (ninety_apart (c := 0) fun j e => by have := of_decide_eq_true e; omega) (t / 2) (t % 2)
      (Nat.mod_lt _ (by decide)) 0 (by decide) 0
    have shape : ∀ s < 2, ∀ b c : Bool, val waves2 2 b c s 0 = b := by decide
    obtain ⟨m, hm⟩ : ∃ m, t / 2 = m + 1 := ⟨t / 2 - 1, by omega⟩
    rw [Nat.div_add_mod, shape _ (Nat.mod_lt _ (by decide)), seed_sources (by decide), ninety_seed, hm,
      r90_zero] at w
    exact w
  · have w := six_centre (seed_row 6) (t / 6) (t % 6) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod, show (fun j : Int => seed (6 * j)) = seed from seed_sources (K := 6) (by decide),
      ninety_seed] at w
    rw [w]
    by_cases c : t % 6 < 2
    · obtain ⟨m, hm⟩ : ∃ m, t / 6 = m + 1 := ⟨t / 6 - 1, by omega⟩
      rw [hm, r90_zero, Bool.and_false]
    · rw [decide_eq_false c]; rfl

/-! ### No other spacing copies one black cell -/

theorem outside (K t : Nat) : ∀ i : Int, i < -(t : Int) ∨ (t : Int) < i → mixed K seed t i = false := by
  induction t with
  | zero => intro i h; have : i ≠ 0 := by omega
            simp [mixed, seed, this]
  | succ t ih =>
    intro i h
    rw [mixed, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    simp [rule]

theorem symm_early (K : Nat) (t : Nat) (ht : t ≤ K) : ∀ i : Int, mixed K seed t (-i) = mixed K seed t i := by
  induction t with
  | zero => intro i; simp [mixed, seed]
  | succ t ih =>
    intro i
    have h := ih (by omega)
    have l : mixed K seed t (-i - 1) = mixed K seed t (i + 1) := by rw [← h (i + 1)]; congr 1; omega
    have r : mixed K seed t (-i + 1) = mixed K seed t (i - 1) := by rw [← h (i - 1)]; congr 1; omega
    rw [mixed, mixed, l, r, h i]
    by_cases z : i % (K : Int) = 0
    · have z' : -i % (K : Int) = 0 :=
        Int.emod_eq_zero_of_dvd (Int.dvd_neg.2 (Int.dvd_of_emod_eq_zero z))
      rw [ite_eq_left z, ite_eq_left z']
      by_cases o : i = 0
      · subst o
        rw [show (0 : Int) - 1 = -(0 + 1) by omega, h]
      · have w : mixed K seed t i = false := by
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
      cases mixed K seed t (i - 1) <;> cases mixed K seed t i <;> cases mixed K seed t (i + 1) <;> rfl

/-- Up to tick `K`, a black cell at a Rule 30 column is the centre one. -/
theorem early_gate {K t : Nat} (ht : t < K) {i : Int} (z : i % (K : Int) = 0) (o : i ≠ 0) :
    mixed K seed t i = false := by
  apply outside
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero z
  have : c ≠ 0 := by rintro rfl; simp at hc; exact o hc
  rcases Int.lt_or_gt_of_ne this with n | n
  · have := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show (0 : Int) ≤ K by omega)
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show (0 : Int) ≤ K by omega)
    omega

theorem early_centre {K : Nat} (t : Nat) (h2 : 2 ≤ t) (ht : t ≤ K) : mixed K seed t 0 = false := by
  induction t with
  | zero => omega
  | succ t ih =>
    have sym : mixed K seed t (0 - 1) = mixed K seed t (0 + 1) := by
      rw [← symm_early K t (by omega) (0 + 1)]; rfl
    rw [mixed, sym, ite_eq_left (by simp)]
    by_cases two : 2 ≤ t
    · rw [ih two (by omega)]; simp [rule]
    · obtain rfl : t = 1 := by omega
      have m : ¬ (1 : Int) % (K : Int) = 0 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; decide
      simp [mixed, seed, rule, m]

/-- From tick 2 to tick `K` the machine is Rule 150. -/
theorem early_step {K t : Nat} (h2 : 2 ≤ t) (ht : t < K) (i : Int) :
    mixed K seed (t + 1) i = xor (xor (mixed K seed t (i - 1)) (mixed K seed t i)) (mixed K seed t (i + 1)) := by
  rw [mixed]
  by_cases z : i % (K : Int) = 0
  · have w : mixed K seed t i = false := by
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
    ∀ d : Nat, d < 13 → mixed K seed (n + 2) ((d : Int) - ((n + 2 : Nat) : Int)) = (edge n).testBit d := by
  induction n with
  | zero =>
    have one : ∀ i : Int, mixed K seed 1 i = decide (-1 ≤ i ∧ i ≤ 1) := by
      intro i
      by_cases a : i < -1 ∨ 1 < i
      · rw [outside K 1 i (by omega)]; simp; omega
      · have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
        have m : ¬ (1 : Int) % (K : Int) = 0 := by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; decide
        have m' : ¬ (-1 : Int) % (K : Int) = 0 := fun e =>
          m (Int.emod_eq_zero_of_dvd (Int.dvd_neg.1 (Int.dvd_of_emod_eq_zero e)))
        rcases this with rfl | rfl | rfl <;> simp [mixed, seed, rule, m, m']
    have two : ∀ i : Int, i ≠ 0 → mixed K seed 2 i =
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
    have b : mixed K seed (n + 2) ((d : Int) - ((n + 2 + 1 : Nat) : Int)) =
        (decide (d ≥ 1) && (edge n).testBit (d - 1)) := by
      by_cases c : 1 ≤ d
      · rw [show (d : Int) - ((n + 2 + 1 : Nat) : Int) = ((d - 1 : Nat) : Int) - ((n + 2 : Nat) : Int) by omega,
          h _ (by omega)]; simp [c]
      · rw [outside _ _ _ (by omega)]; simp [c]
    have a : mixed K seed (n + 2) ((d : Int) - ((n + 2 + 1 : Nat) : Int) - 1) =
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
    (∀ i : Int, mixed K seed K i = decide (i = -(K : Int) ∨ i = K)) ↔ K = 2 ∨ K = 6 := by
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
  · rintro (rfl | rfl) i
    · have c := two_copies 0 seed_two 1 i
      rw [show (fun j : Int => seed (2 * j)) = seed from seed_sources (K := 2) (by decide)] at c
      exact c.trans (copy_shape (K := 2) (by decide) i)
    · have c := six_copies (seed_row 6) 1 i
      rw [show (fun j : Int => seed (6 * j)) = seed from seed_sources (K := 6) (by decide)] at c
      exact c.trans (copy_shape (K := 6) (by decide) i)

/-- **Only for `K = 6` does Rule 90 copy every row that is black only at multiples of `K`.** -/
theorem copies_iff {K : Nat} (hK : 0 < K) :
    (∀ x : Int → Bool, (∀ i : Int, i % (K : Int) ≠ 0 → x i = false) → ∀ i : Int, mixed K x K i =
      (decide (i % (K : Int) = 0) && ninety (fun j => x (K * j)) 1 (i / K))) ↔ K = 6 := by
  constructor
  · intro h
    have one := (copy_iff hK).1 fun i => by
      rw [h seed (seed_row K), seed_sources hK]; exact copy_shape hK i
    rcases one with rfl | rfl
    · have bad := h (fun i => decide (i = 0 ∨ i = 2))
        (fun i z => decide_eq_false (by rintro (rfl | rfl) <;> exact z (by decide))) 0
      exact absurd bad (by decide)
    · rfl
  · rintro rfl x h i
    exact six_copies h 1 i

/-! ### A column that never repeats -/

/-- For `K = 2` the column at `-2` is the column `-1` of Rule 90 at half speed. -/
theorem column_eq (t : Nat) : mixed 2 seed t (-2) = r90Cell (t / 2) (-1) := by
  have w := wave_law (K := 2) (by decide) check2 (first_row (seed_row 2))
    (ninety_apart (c := 0) fun j e => by have := of_decide_eq_true e; omega) (t / 2) (t % 2)
    (Nat.mod_lt _ (by decide)) 0 (by decide) (-1)
  have shape : ∀ s < 2, ∀ b c : Bool, val waves2 2 b c s 0 = b := by decide
  rw [Nat.div_add_mod, shape _ (Nat.mod_lt _ (by decide)), seed_sources (by decide), ninety_seed] at w
  exact w

/-- For `K = 2` the column at `-2` is black at `2 n` and `2 n + 1` with `n + 1 = 2 ^ k`, `k ≥ 1`. -/
theorem column_iff (t : Nat) : mixed 2 seed t (-2) = true ↔ ∃ k, 0 < k ∧ t / 2 + 1 = 2 ^ k := by
  rw [column_eq, r90_side]

/-- For `K = 2` the column at `-2` is not eventually periodic, although the centre is
white from tick 2 on. -/
theorem column_not_periodic : ¬ EventuallyPeriodic (fun t => mixed 2 seed t (-2)) := by
  rintro ⟨T, p, hp, per⟩
  refine r90_side_not_periodic ⟨T, p, hp, fun n hn => ?_⟩
  have a := per (2 * n) (by omega)
  have b := per (2 * n + p) (by omega)
  simp only [column_eq] at a b
  rw [a, show (2 * n + p + p) / 2 = n + p by omega, show 2 * n / 2 = n by omega] at b
  exact b

/-! ### Rules 30 and 90 on a checkerboard -/

/-- Rule 30 at the cells with `t + i` even, Rule 90 at the others, one black cell. -/
def board : Nat → Int → Bool
  | 0, i => decide (i = 0)
  | t + 1, i =>
    if ((t : Int) + i) % 2 = 0 then rule (board t (i - 1)) (board t i) (board t (i + 1))
    else xor (board t (i - 1)) (board t (i + 1))

/-- The whole pattern: Rule 90 where `t + i` is even, the same row moved right by one elsewhere. -/
theorem board_law (t : Nat) : ∀ i : Int, board t i =
    if (t + i) % 2 = 0 then r90Cell t i else decide (i ≤ t) && r90Cell t (i - 1) := by
  induction t with
  | zero =>
    intro i
    by_cases h : i = 0
    · subst h; decide
    · by_cases c : i ≤ 0
      · rw [r90_outside 0 (i - 1) (by omega), r90_outside 0 i (by omega)]; simp [board, h]
      · rw [r90_outside 0 i (by omega), decide_eq_false (by omega)]; simp [board, h]
  | succ t ih =>
    intro i
    rw [board, ih, ih, ih]
    by_cases h : ((t : Int) + i) % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega),
        ite_eq_right (by omega), show i + 1 - 1 = i by omega, r90Cell, show i - 1 + 1 = i by omega]
      by_cases c : i ≤ t
      · simp only [rule, decide_eq_true (show i - 1 ≤ (t : Int) by omega),
          decide_eq_true (show i ≤ ((t + 1 : Nat) : Int) by omega), Bool.true_and]
        cases r90Cell t i <;> cases r90Cell t (i - 1 - 1) <;> simp
      · rw [r90_outside t i (by omega), show decide (i - 1 ≤ (t : Int)) =
          decide (i ≤ ((t + 1 : Nat) : Int)) from decide_eq_decide.2 (by omega)]
        simp only [rule, Bool.and_false, Bool.or_false, Bool.xor_false]
    · rw [ite_eq_right h, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), r90Cell]

/-- From tick 1 on the centre of the checkerboard is the column `-1` of Rule 90. -/
theorem board_centre (t : Nat) : board (t + 1) 0 = r90Cell (t + 1) (-1) := by
  rw [board_law]
  by_cases h : ((t + 1 : Nat) : Int) % 2 = 0
  · rw [ite_eq_left (by omega), r90_zero, r90_odd (by omega)]
  · rw [ite_eq_right (by omega), decide_eq_true (by omega)]; rfl

/-- The centre of the checkerboard is black exactly at the ticks one below a power of two. -/
theorem board_iff (t : Nat) : board t 0 = true ↔ ∃ k, t + 1 = 2 ^ k := by
  rcases t with _ | t
  · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
  · rw [board_centre, r90_side]
    constructor
    · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
    · rintro ⟨k, h⟩
      refine ⟨k, ?_, h⟩
      rcases k with _ | k
      · simp at h
      · omega

theorem board_not_periodic : ¬ EventuallyPeriodic fun t => board t 0 := by
  rintro ⟨T, p, hp, h⟩
  refine r90_side_not_periodic ⟨T + 1, p, hp, fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have := h (s + 1) (by omega)
  simp only at this ⊢
  rw [show s + 1 + p = s + p + 1 by omega] at this ⊢
  rwa [board_centre, board_centre] at this

end Ruliology.CellularAutomata.Rule30SelfCopy
