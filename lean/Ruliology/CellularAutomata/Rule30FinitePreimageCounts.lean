module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Rule 30: how many rows of each width have two, one or no finite preimage

`Rule30ZeroBoundary.back b y` is the unique preimage of `y` under the zero-wall step with depth-`1`
cell `b`, so every row has exactly two preimages, one for each `b`. This module counts, over all
finite rows of a given width, how many of the two are finitely supported. Rows are natural numbers,
as in `Rule30ZeroBoundary.IntegerForm`: a row of width `W` is a `Y < 2 ^ W`.

Let `h 0 = 1`, `h 1 = 2`, `h 2 = 3` and `h (n + 3) = h (n + 2) + 2 * h n`. Among the
`2 ^ (n + 2)` rows of width `n + 2`, for every `n`:

* `count_two`: `2 ^ n - h n` have two finite preimages;
* `count_one`: `2 * h n` have exactly one;
* `count_none`: `3 * 2 ^ n - h n` have none.

`h_bound` gives `h n * 10 ^ n ≤ 2 * 17 ^ n`, so the proportions tend to `1/4`, `0` and `3/4`: a
row with exactly one finite preimage becomes exponentially rare.
`hasPre_iff_finSupp` states that the predicate counted, `hasPre b Y`, is
`FinSupp (back b (rowOfNat Y))`, the property decided by `Rule30ZeroBoundary.back_fin_iff`.

**Method.** The finite preimages of the rows of width `n + 2` are the numbers below `2 ^ (n + 1)`,
half of them even and half odd, and `F` is injective on each half (`F_inj`); this gives `2 ^ n` rows
with a finite preimage on each side. Whether the even preimage `2 z` has a finite odd partner is
read from the bits of `z` by a transducer on two adjacent cells of both rows (`partner_iff`): the
partner is finite exactly when the two rows have merged. The numbers of words of length `n` that
do not merge satisfy, from each of the `16` states, the same linear recurrence as `h`; it holds at
length `0` by a check of the `16` states and passes to every length because the counts of length
`n + 1` are sums of counts of length `n`.

`Rule30PredecessorCounts` counts predecessors on cyclic registers; here the rows are half-infinite,
beside the white wall, and finiteness of the preimage is the condition.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30FinitePreimageCounts

open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm

/-! ### Finite preimages -/

/-- `Y` has a finite preimage whose cell beside the wall is `b`. -/
def hasPre (b : Bool) (Y : Nat) : Bool :=
  (List.range (Y + 1)).any fun x => x.testBit 0 == b && F x == Y

theorem F_lt {x n : Nat} (hx : x < 2 ^ n) : F x < 2 ^ (n + 1) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hz : ∀ k, n ≤ k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk))
  rw [testBit_F_succ, hz _ (by omega), hz _ (by omega), hz _ (by omega)]
  rfl

/-- The step widens every nonzero row by one cell. -/
theorem lt_of_F_lt {x n : Nat} (h : F x < 2 ^ (n + 1)) : x < 2 ^ n := by
  refine Classical.byContradiction fun hx => ?_
  have hx0 : x ≠ 0 := by
    intro h0
    have := Nat.two_pow_pos n
    omega
  have hm : n ≤ x.log2 := (Nat.le_log2 hx0).2 (by omega)
  have htop : x.testBit x.log2 = true := Nat.testBit_log2 hx0
  have hz : ∀ k, x.log2 < k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hk))
  have h1 : (F x).testBit (x.log2 + 1) = true := by
    rw [testBit_F_succ, hz _ (by omega), hz _ (by omega), htop]
    rfl
  have h2 : (F x).testBit (x.log2 + 1) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem le_F (x : Nat) : x ≤ F x := by
  refine Classical.byContradiction fun h => ?_
  have hx0 : x ≠ 0 := by omega
  have h1 : F x < 2 ^ (x.log2 + 1) := Nat.lt_trans (by omega) Nat.lt_log2_self
  have h2 := lt_of_F_lt h1
  have h3 := Nat.log2_self_le hx0
  omega

theorem hasPre_iff (b : Bool) (Y : Nat) :
    hasPre b Y = true ↔ ∃ x, x.testBit 0 = b ∧ F x = Y := by
  simp only [hasPre, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, _, h⟩
    exact ⟨x, h⟩
  · rintro ⟨x, h0, h⟩
    exact ⟨x, by have := le_F x; omega, h0, h⟩

/-- The predicate counted here is finiteness of the kit's backward transducer. -/
theorem hasPre_iff_finSupp (b : Bool) (Y : Nat) :
    hasPre b Y = true ↔ FinSupp (back b (rowOfNat Y)) := by
  rw [hasPre_iff]
  constructor
  · rintro ⟨x, h0, h⟩
    have he : ∀ k, zrow (rowOfNat x) 0 k = back (rowOfNat x 1) (rowOfNat Y) k :=
      eq_back fun k _ => by rw [zrow_rowOfNat_one, h]
    obtain ⟨W, hW⟩ := finSupp_rowOfNat x
    refine ⟨W, fun k hk => ?_⟩
    have := he k
    rw [show rowOfNat x 1 = b from h0, zrow_zero_of_pos _ (by omega), hW k hk] at this
    exact this.symm
  · rintro ⟨W, hW⟩
    have hW' : ∀ k, W + 1 < k → back b (rowOfNat Y) k = false := fun k hk => hW k (by omega)
    have hr := rowOfNat_natOfRow hW'
    refine ⟨natOfRow (back b (rowOfNat Y)) (W + 1), ?_, ?_⟩
    · exact hr 1 (by omega)
    · apply Nat.eq_of_testBit_eq
      intro i
      show rowOfNat (F _) (i + 1) = rowOfNat Y (i + 1)
      rw [← zrow_rowOfNat_one, zrow_congr hr 1 (i + 1), zrow_back _ _ _ (by omega)]

/-- `F` is injective on the rows with a given cell beside the wall. -/
theorem F_inj {x y : Nat} (h0 : x.testBit 0 = y.testBit 0) (h : F x = F y) : x = y := by
  have key : ∀ i, x.testBit i = y.testBit i ∧ x.testBit (i + 1) = y.testBit (i + 1) := by
    intro i
    induction i with
    | zero =>
      refine ⟨h0, ?_⟩
      have h1 : (F x).testBit 0 = (F y).testBit 0 := by rw [h]
      rw [testBit_F_zero, testBit_F_zero, h0] at h1
      simpa using h1
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have h1 : (F x).testBit (i + 1) = (F y).testBit (i + 1) := by rw [h]
      rw [testBit_F_succ, testBit_F_succ, ih.1, ih.2] at h1
      simpa using h1
  exact Nat.eq_of_testBit_eq fun i => (key i).1

/-! ### The transducer of the two preimages -/

/-- Two adjacent cells of the even row, then of the odd row. -/
abbrev State := Bool × Bool × Bool × Bool

/-- Read the next cell `c` of the even row; the odd row has the same successor. -/
def step (s : State) (c : Bool) : State :=
  (s.2.1, c, s.2.2.2, c ^^ (s.2.1 || s.1) ^^ (s.2.2.2 || s.2.2.1))

/-- The state after `n` cells of `z`. -/
def run (s : State) (z : Nat) : Nat → State
  | 0 => s
  | n + 1 => step (run s z n) (z.testBit n)

/-- The wall and the first cells `0` and `1`. -/
def start : State := (false, false, false, true)

def zero : State := (false, false, false, false)

/-- The rows have merged: two further white cells give the zero state. -/
def merged (s : State) : Bool := step (step s false) false == zero

theorem run_succ_left (s : State) (z : Nat) :
    ∀ n, run s z (n + 1) = run (step s (z.testBit 0)) (z / 2) n
  | 0 => rfl
  | n + 1 => by
    show step (run s z (n + 1)) (z.testBit (n + 1)) = _
    rw [run_succ_left s z n, Nat.testBit_succ]
    rfl

theorem run_zero (z n : Nat) (hz : ∀ i, n ≤ i → z.testBit i = false) (s : State)
    (h : run s z n = zero) : ∀ k, run s z (n + k) = zero
  | 0 => h
  | k + 1 => by
    show step (run s z (n + k)) (z.testBit (n + k)) = zero
    rw [run_zero z n hz s h k, hz _ (by omega)]
    rfl

theorem bit_double (z i : Nat) : (2 * z).testBit (i + 1) = z.testBit i := by
  rw [Nat.testBit_succ, show 2 * z / 2 = z by omega]

theorem bit_double_zero (z : Nat) : (2 * z).testBit 0 = false := by
  rw [Nat.testBit_zero]
  simp

/-- The run follows any odd row with the same successor. -/
theorem run_follows {y z : Nat} (hy : y.testBit 0 = true) (h : F y = F (2 * z)) :
    ∀ n, run start z (n + 1) =
      ((2 * z).testBit n, (2 * z).testBit (n + 1), y.testBit n, y.testBit (n + 1)) := by
  intro n
  induction n with
  | zero =>
    have h1 : (F y).testBit 0 = (F (2 * z)).testBit 0 := by rw [h]
    rw [testBit_F_zero, testBit_F_zero, hy, bit_double_zero, bit_double] at h1
    show step start (z.testBit 0) = _
    rw [bit_double_zero, bit_double, hy]
    simp only [step, start]
    revert h1
    cases z.testBit 0 <;> cases y.testBit (0 + 1) <;> decide
  | succ n ih =>
    have h1 : (F y).testBit (n + 1) = (F (2 * z)).testBit (n + 1) := by rw [h]
    rw [testBit_F_succ, testBit_F_succ, bit_double z (n + 1)] at h1
    show step (run start z (n + 1)) (z.testBit (n + 1)) = _
    rw [ih, bit_double z (n + 1)]
    simp only [step]
    revert h1
    cases z.testBit (n + 1) <;> cases (2 * z).testBit n <;> cases (2 * z).testBit (n + 1) <;>
      cases y.testBit n <;> cases y.testBit (n + 1) <;> cases y.testBit (n + 1 + 1) <;> decide

theorem run_even (z : Nat) : ∀ n, (run start z n).2.1 = (2 * z).testBit n
  | 0 => (bit_double_zero z).symm
  | n + 1 => (bit_double z n).symm

/-- The even row `2 z` with `z < 2 ^ n` has a finite odd partner exactly when the run merges. -/
theorem partner_iff {z n : Nat} (hz : z < 2 ^ n) :
    (∃ y, y.testBit 0 = true ∧ F y = F (2 * z)) ↔ merged (run start z n) = true := by
  have hzb : ∀ i, n ≤ i → z.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hi))
  have hm : merged (run start z n) = true ↔ run start z (n + 2) = zero := by
    show (step (step _ false) false == zero) = true ↔
      step (step _ (z.testBit n)) (z.testBit (n + 1)) = zero
    rw [hzb n (by omega), hzb (n + 1) (by omega), beq_iff_eq]
  rw [hm]
  constructor
  · rintro ⟨y, hy, h⟩
    have h2z : 2 * z < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    have hyl : y < 2 ^ (n + 1) := lt_of_F_lt (by rw [h]; exact F_lt h2z)
    rw [run_follows hy h (n + 1), bit_double, bit_double, hzb _ (by omega), hzb _ (by omega),
      Nat.testBit_lt_two_pow hyl,
      Nat.testBit_lt_two_pow (Nat.lt_trans hyl (Nat.pow_lt_pow_right (by decide) (by omega)))]
    rfl
  · intro h
    have hall := run_zero z (n + 2) (fun i hi => hzb i (by omega)) start h
    let L : Nat → Bool := fun k => (run start z (k - 1)).2.2.2
    let y := natOfRow L (n + 2)
    have hy : ∀ i, y.testBit i = (run start z i).2.2.2 := by
      intro i
      show (natOfRow L (n + 2)).testBit i = _
      rw [testBit_natOfRow]
      by_cases hi : i < n + 2
      · simp [hi, L]
      · have := hall (i - (n + 2))
        rw [show n + 2 + (i - (n + 2)) = i by omega] at this
        simp [hi, this, zero]
    refine ⟨y, by rw [hy]; rfl, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [testBit_F_zero, testBit_F_zero, hy, hy, bit_double, bit_double_zero]
      show ((step start (z.testBit 0)).2.2.2 ^^ true) = _
      cases z.testBit 0 <;> rfl
    | succ i =>
      rw [testBit_F_succ, testBit_F_succ, hy, hy, hy, ← run_even, ← run_even, ← run_even]
      show ((step (step (run start z i) (z.testBit i)) (z.testBit (i + 1))).2.2.2 ^^
          ((step (run start z i) (z.testBit i)).2.2.2 || (run start z i).2.2.2)) =
        ((step (step (run start z i) (z.testBit i)) (z.testBit (i + 1))).2.1 ^^
          ((step (run start z i) (z.testBit i)).2.1 || (run start z i).2.1))
      generalize run start z i = s
      obtain ⟨a, b, c, d⟩ := s
      cases z.testBit i <;> cases z.testBit (i + 1) <;> cases a <;> cases b <;> cases c <;>
        cases d <;> rfl

/-! ### Counting the runs that do not merge -/

/-- `1, 2, 3, 5, 9, 15, 25, 43, 73, 123, …` -/
def h : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | n + 3 => h (n + 2) + 2 * h n

/-- The number of words of length `n` after which the state `s` has not merged. -/
def unmerged : Nat → State → Nat
  | 0, s => if merged s then 0 else 1
  | n + 1, s => unmerged n (step s false) + unmerged n (step s true)

theorem unmerged_base : ∀ a b c d : Bool,
    unmerged 3 (a, b, c, d) = unmerged 2 (a, b, c, d) + 2 * unmerged 0 (a, b, c, d) := by
  decide +kernel

theorem unmerged_rec : ∀ (n : Nat) (s : State),
    unmerged (n + 3) s = unmerged (n + 2) s + 2 * unmerged n s
  | 0, (a, b, c, d) => unmerged_base a b c d
  | n + 1, s => by
    have h0 := unmerged_rec n (step s false)
    have h1 := unmerged_rec n (step s true)
    show unmerged (n + 3) _ + unmerged (n + 3) _ =
      (unmerged (n + 2) _ + unmerged (n + 2) _) + 2 * (unmerged n _ + unmerged n _)
    omega

theorem unmerged_start : ∀ n, unmerged n start = h n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by rw [unmerged_rec, unmerged_start (n + 2), unmerged_start n]; rfl

theorem countP_range_double (p : Nat → Bool) : ∀ n,
    (List.range (2 * n)).countP p =
      (List.range n).countP (fun z => p (2 * z)) + (List.range n).countP (fun z => p (2 * z + 1))
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.range_succ]
    simp only [List.countP_append, countP_range_double p n, List.countP_singleton]
    omega

theorem count_run : ∀ (n : Nat) (s : State),
    (List.range (2 ^ n)).countP (fun z => !merged (run s z n)) = unmerged n s
  | 0, s => by
    show (List.range 1).countP _ = _
    simp only [List.range_one, List.countP_singleton, run, unmerged]
    cases merged s <;> rfl
  | n + 1, s => by
    rw [Nat.pow_succ, Nat.mul_comm, countP_range_double]
    show _ = unmerged n (step s false) + unmerged n (step s true)
    rw [← count_run n (step s false), ← count_run n (step s true)]
    congr 1 <;> congr 1 <;> funext z
    · rw [run_succ_left, bit_double_zero, show 2 * z / 2 = z by omega]
    · rw [run_succ_left, show (2 * z + 1).testBit 0 = true by rw [Nat.testBit_zero]; simp,
        show (2 * z + 1) / 2 = z by omega]

/-! ### Transfer to the rows -/

theorem nodup_map {f : Nat → Nat} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List Nat}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hl => by
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at hl
    refine ⟨fun hm => ?_, nodup_map hf hl.2⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    rw [hf _ _ he] at hb
    exact hl.1 hb

/-- Counting along an injection. -/
theorem count_transfer (f : Nat → Nat) (hf : ∀ x y, f x = f y → x = y) (p q : Nat → Bool)
    (m n : Nat) (hpq : ∀ Y, (Y < m ∧ p Y = true) ↔ ∃ z, (z < n ∧ q z = true) ∧ f z = Y) :
    (List.range m).countP p = (List.range n).countP q := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.length_map (as := (List.range n).filter q) f]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
    (nodup_map hf (List.nodup_range.filter _))]
  intro Y
  simp only [List.mem_filter, List.mem_range, List.mem_map]
  exact hpq Y

theorem width_iff (x n : Nat) : F x < 2 ^ (n + 2) ↔ x < 2 ^ (n + 1) := ⟨lt_of_F_lt, F_lt⟩

theorem even_form {x : Nat} (hx : x.testBit 0 = false) : ∃ z, x = 2 * z := by
  rw [Nat.testBit_zero] at hx
  exact ⟨x / 2, by have := of_decide_eq_false hx; omega⟩

theorem odd_form {x : Nat} (hx : x.testBit 0 = true) : ∃ z, x = 2 * z + 1 := by
  rw [Nat.testBit_zero] at hx
  exact ⟨x / 2, by have := of_decide_eq_true hx; omega⟩

theorem bit_odd_zero (z : Nat) : (2 * z + 1).testBit 0 = true := by
  rw [Nat.testBit_zero]
  exact decide_eq_true (by omega)

theorem count_true (n : Nat) : (List.range n).countP (fun _ => true) = n := by
  rw [List.countP_true, List.length_range]

/-- `2 ^ n` rows of width `n + 2` have a finite even preimage. -/
theorem count_even (n : Nat) : (List.range (2 ^ (n + 2))).countP (hasPre false) = 2 ^ n := by
  rw [count_transfer (fun z => F (2 * z)) (fun x y hxy => by
      have := F_inj (by rw [bit_double_zero, bit_double_zero]) hxy
      omega) (hasPre false) (fun _ => true) (2 ^ (n + 2)) (2 ^ n) ?_, count_true]
  intro Y
  rw [hasPre_iff]
  constructor
  · rintro ⟨hY, x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := even_form hx
    have := (width_iff _ _).1 hY
    rw [Nat.pow_succ] at this
    exact ⟨z, ⟨by omega, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨hz, _⟩, rfl⟩
    exact ⟨(width_iff _ _).2 (by rw [Nat.pow_succ]; omega), 2 * z, bit_double_zero z, rfl⟩

/-- `2 ^ n` rows of width `n + 2` have a finite odd preimage. -/
theorem count_odd (n : Nat) : (List.range (2 ^ (n + 2))).countP (hasPre true) = 2 ^ n := by
  rw [count_transfer (fun z => F (2 * z + 1)) (fun x y hxy => by
      have := F_inj (by rw [bit_odd_zero, bit_odd_zero]) hxy
      omega) (hasPre true) (fun _ => true) (2 ^ (n + 2)) (2 ^ n) ?_, count_true]
  intro Y
  rw [hasPre_iff]
  constructor
  · rintro ⟨hY, x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := odd_form hx
    have := (width_iff _ _).1 hY
    rw [Nat.pow_succ] at this
    exact ⟨z, ⟨by omega, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨hz, _⟩, rfl⟩
    exact ⟨(width_iff _ _).2 (by rw [Nat.pow_succ]; omega), 2 * z + 1, bit_odd_zero z, rfl⟩

theorem countP_not (p : Nat → Bool) (l : List Nat) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem count_two_add (n : Nat) :
    (List.range (2 ^ (n + 2))).countP (fun Y => hasPre false Y && hasPre true Y) + h n = 2 ^ n := by
  rw [count_transfer (fun z => F (2 * z)) (fun x y hxy => by
      have := F_inj (by rw [bit_double_zero, bit_double_zero]) hxy
      omega) _ (fun z => merged (run start z n)) (2 ^ (n + 2)) (2 ^ n) ?_,
    ← unmerged_start, ← count_run, countP_not, List.length_range]
  intro Y
  rw [Bool.and_eq_true, hasPre_iff, hasPre_iff]
  constructor
  · rintro ⟨hY, ⟨x, hx, rfl⟩, hy⟩
    obtain ⟨z, rfl⟩ := even_form hx
    have := (width_iff _ _).1 hY
    rw [Nat.pow_succ] at this
    have hz : z < 2 ^ n := by omega
    exact ⟨z, ⟨hz, (partner_iff hz).1 hy⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hm⟩, rfl⟩
    exact ⟨(width_iff _ _).2 (by rw [Nat.pow_succ]; omega), ⟨2 * z, bit_double_zero z, rfl⟩,
      (partner_iff hz).2 hm⟩

theorem countP_split (p q : Nat → Bool) (l : List Nat) :
    l.countP p + l.countP q =
        2 * l.countP (fun x => p x && q x) + l.countP (fun x => p x ^^ q x) ∧
      l.countP (fun x => p x && q x) + l.countP (fun x => p x ^^ q x) +
        l.countP (fun x => !p x && !q x) = l.length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> cases q a <;> simp <;> omega

/-! ### The counts -/

/-- Rows of width `n + 2` with two finite preimages. -/
theorem count_two (n : Nat) :
    (List.range (2 ^ (n + 2))).countP (fun Y => hasPre false Y && hasPre true Y) = 2 ^ n - h n := by
  have := count_two_add n
  omega

/-- Rows of width `n + 2` with exactly one finite preimage. -/
theorem count_one (n : Nat) :
    (List.range (2 ^ (n + 2))).countP (fun Y => hasPre false Y ^^ hasPre true Y) = 2 * h n := by
  have h1 := count_two_add n
  have h2 := (countP_split (hasPre false) (hasPre true) (List.range (2 ^ (n + 2)))).1
  rw [count_even, count_odd] at h2
  omega

/-- Rows of width `n + 2` with no finite preimage. -/
theorem count_none (n : Nat) :
    (List.range (2 ^ (n + 2))).countP (fun Y => !hasPre false Y && !hasPre true Y) =
      3 * 2 ^ n - h n := by
  have h1 := count_two_add n
  have h2 := count_one n
  have h3 := (countP_split (hasPre false) (hasPre true) (List.range (2 ^ (n + 2)))).2
  rw [List.length_range, h2] at h3
  have h4 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_add, Nat.mul_comm]
  omega

/-- Rows with exactly one finite preimage are exponentially rare: `h n ≤ 2 * 1.7 ^ n`. -/
theorem h_bound : ∀ n, h n * 10 ^ n ≤ 2 * 17 ^ n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    have h1 := h_bound (n + 2)
    have h2 := h_bound n
    have e1 : h (n + 3) * 10 ^ (n + 3) =
        10 * (h (n + 2) * 10 ^ (n + 2)) + 2000 * (h n * 10 ^ n) := by
      show (h (n + 2) + 2 * h n) * 10 ^ (n + 3) = _
      simp only [Nat.pow_succ]
      grind
    have e2 : 17 ^ (n + 2) = 289 * 17 ^ n := by simp only [Nat.pow_succ]; omega
    have e3 : 17 ^ (n + 3) = 4913 * 17 ^ n := by simp only [Nat.pow_succ]; omega
    rw [e1, e3]
    rw [e2] at h1
    omega

end Rule30FinitePreimageCounts
end Ruliology.CellularAutomata
