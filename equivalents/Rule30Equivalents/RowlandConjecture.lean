module

public import Rule30Equivalents.Odometer
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Nat.Bitwise
public import Ruliology.CellularAutomata.Rule30FrozenRuler

/-!
# Rowland's Conjecture 1: the integer points of the right edge's odometer

E. S. Rowland, *Local nested structure in rule 30*, Complex Systems 16 (2006) 239–258, §3, runs
rule 86 (rule 30 reflected and shifted so that the left edge stays put) from a row `R` with white
tails whose first black cell is cell 1, and writes `ι_R(t)` for the number of black cells at the
start of row `t`. For the single seed `I`, `ι_I(t) = a(ord₂(t + 1))` with
`a = 1, 3, 4, 6, 7, 9, 15, 16, …` (OEIS A094604), which is not periodic.

**Conjecture 1** (Rowland). If `ι_R` is not periodic, then `R = f^r I` for some `r ≥ 0`.
He checked it for central parts of at most 24 cells.

Rowland's frame is the frame of the right edge of `TFunction`: cell `m` of his row is bit `m - 1`
of a natural number `x`, rule 86 is `Φ`, and `ι_x(t)` is the number of trailing ones of `Φ^t(x)`
(`iota`). The orbit closure `K` of the seed in `{0,1}^ℕ` is the odometer of `Odometer`.
`InK y` says that every prefix of `y` is a prefix of a row; `inK_iff_mem_closure` and
`inK_iff_mem_range_ψ` identify it with `K`. Natural numbers are the points that end in zeros
(`bits x`), negative integers the points that end in ones (`nbits v`, the 2-adic `-1 - v`).

* `iota_periodic_iff`, `iota_eventuallyPeriodic_iff`: for every `x : ℕ`, `ι_x` is periodic iff
  it is eventually periodic iff `x ∉ K`. If `x ∉ K`, some level `2^n` separates the cycle of `x`
  from that of `1`, which contains `-1 ≡ 2^n - 1`; so `ι_x < n`, with period `2^n`. If `x ∈ K`,
  the orbit of `x` comes back near `-1`, so `ι_x` is unbounded.
* `conjecture1_iff_nat`: Conjecture 1 iff the natural numbers in `K` are exactly the rows.
* `conjecture1_iff_neg`: Conjecture 1 iff the only negative integer in `K` is `-1`. `Φ⁻¹` maps a
  natural number to a natural number or a negative integer (`Ginv_bits_cases`), and `Φ` maps a
  negative integer to a natural number. Going back from a natural point of `K` that is not a row,
  the values decrease until `Φ⁻¹` leaves `ℕ` at a negative integer of `K` other than `-1`.
* `conjecture1_iff_integer_points`: both at once, `K ∩ ℤ = {rows} ∪ {-1}`.
* `conjecture1_iff_frozenRuler`: in the words of `Rule30FrozenRuler`, Conjecture 1 says that every
  finite row whose edge code agrees with the single cell's orbit at every depth (the first case of
  `depth_dichotomy`) is a row of the single cell. Prize entry R30-20261027-61e435 lists this as
  open.
* `conjecture1_iff_runs`: Conjecture 1 iff for every `w` the black runs that start just left of a
  white cell at `w` (bit `w + 1` upward) have bounded length in the rows. By compactness, unbounded
  runs at `w` converge to a negative integer of `K` whose highest white cell is `w`.
* `conjecture1_below`: the finite form. Bounded runs at every `w < Q` give Conjecture 1 for every
  central part of at most `Q` cells.
* `conjecture1_lt_two_pow_32`: a kernel certificate. The cycle of `1` modulo `2^51` has `2^20`
  points, and in each one bits 32 to 50 are not all black unless bits 0 to 50 are. So
  Conjecture 1 holds for central parts of at most 32 cells.

The same criterion at precision `2^100` (a cycle of `2^41` points, run in C) covers central parts
of at most 59 cells. All of this concerns the right edge, as `Odometer` does. It does not reach
the center column, and no relation between Conjecture 1 and Problem 1 is known.
-/

@[expose] public section

namespace Rule30Equivalents.RowlandConjecture

open TFunction Odometer

/-! ### Trailing ones -/

/-- The number of trailing ones of `x`, that is `v₂(x + 1)`. -/
def ones (x : ℕ) : ℕ := if x % 2 = 1 then ones (x / 2) + 1 else 0
termination_by x
decreasing_by omega

theorem le_ones_iff : ∀ (n x : ℕ), n ≤ ones x ↔ ∀ j < n, x.testBit j = true
  | 0, x => by simp
  | n + 1, x => by
    rw [ones]
    by_cases h : x % 2 = 1
    · simp only [h, ↓reduceIte]
      rw [Nat.add_le_add_iff_right, le_ones_iff n (x / 2)]
      constructor
      · intro hj j hjn
        rcases j with _ | j
        · simp [Nat.testBit_zero, h]
        · rw [Nat.testBit_add_one]
          exact hj j (by omega)
      · intro hj j hjn
        rw [← Nat.testBit_add_one]
        exact hj (j + 1) (by omega)
    · simp only [h, ↓reduceIte]
      constructor
      · intro h'
        exact absurd h' (by omega)
      · intro hj
        have := hj 0 (by omega)
        simp [Nat.testBit_zero, h] at this

theorem ones_eq_of_agree {x y n : ℕ} (hx : ∃ j < n, x.testBit j = false)
    (h : ∀ j < n, x.testBit j = y.testBit j) : ones x = ones y := by
  obtain ⟨j0, hj0, hx0⟩ := hx
  have key : ∀ m, m ≤ ones x ↔ m ≤ ones y := by
    intro m
    rw [le_ones_iff, le_ones_iff]
    constructor
    · intro hm j hj
      by_cases hjn : j < n
      · rw [← h j hjn]
        exact hm j hj
      · have := hm j0 (by omega)
        rw [hx0] at this
        exact absurd this (by simp)
    · intro hm j hj
      by_cases hjn : j < n
      · rw [h j hjn]
        exact hm j hj
      · have := hm j0 (by omega)
        rw [← h j0 hj0, hx0] at this
        exact absurd this (by simp)
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

/-! ### Orbits modulo powers of two -/

theorem orbit_add (x s : ℕ) : ∀ t, orbit x (s + t) = orbit (orbit x s) t
  | 0 => rfl
  | t + 1 => by
    show Phi (orbit x (s + t)) = Phi (orbit (orbit x s) t)
    rw [orbit_add x s t]

theorem orbit_succ' (x k : ℕ) : orbit x (k + 1) = orbit (Phi x) k := by
  rw [Nat.add_comm, orbit_add]
  rfl

theorem orbit_mod {x y n : ℕ} (h : x % 2 ^ n = y % 2 ^ n) :
    ∀ t, orbit x t % 2 ^ n = orbit y t % 2 ^ n
  | 0 => h
  | t + 1 => Phi_mod (orbit_mod h t)

theorem mod_two_pow_of_le {a b m n : ℕ} (hmn : m ≤ n) (h : a % 2 ^ n = b % 2 ^ n) :
    a % 2 ^ m = b % 2 ^ m := by
  rw [← Nat.mod_mod_of_dvd a (pow_dvd_pow 2 hmn), h, Nat.mod_mod_of_dvd b (pow_dvd_pow 2 hmn)]

/-- `Φ^(k 2^j)` is the identity modulo `2^(j+1)`. -/
theorem orbit_mul_two_pow_mod (a j : ℕ) :
    ∀ k, orbit a (k * 2 ^ j) % 2 ^ (j + 1) = a % 2 ^ (j + 1)
  | 0 => by rw [Nat.zero_mul]; rfl
  | k + 1 => by
    rw [Nat.add_one_mul, orbit_add, orbit_two_pow_mod]
    exact orbit_mul_two_pow_mod a j k

/-- Two numbers agree below bit `n` iff they agree modulo `2^n`. -/
theorem testBit_agree_iff_mod {a b n : ℕ} :
    (∀ j < n, a.testBit j = b.testBit j) ↔ a % 2 ^ n = b % 2 ^ n := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < n
    · simp [hi, h i hi]
    · simp [hi]
  · intro h j hj
    have := congrArg (fun z => z.testBit j) h
    simpa [Nat.testBit_mod_two_pow, hj] using this

theorem testBit_one (i : ℕ) : (1 : ℕ).testBit i = decide (i = 0) := by
  rcases i with _ | i
  · rfl
  · simp [Nat.testBit_add_one]

/-- `Φ(-1) = 1`: modulo `2^n`, `Φ(2^n - 1) = 1`. -/
theorem Phi_two_pow_sub_one_mod (n : ℕ) : Phi (2 ^ n - 1) % 2 ^ n = 1 % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, testBit_one]
  by_cases hi : i < n
  · rw [testBit_Phi, Nat.testBit_two_pow_sub_one]
    unfold low
    rcases i with _ | _ | i
    · simp [hi]
    · simp [hi, show 0 < n by omega]
    · simp [hi, Nat.testBit_two_pow_sub_one, show i + 1 < n by omega]
  · simp [hi]

/-- Row `2^m - 1` of the seed is `-1` modulo `2^(m+1)`. -/
theorem orbit_one_pred_mod (m : ℕ) :
    orbit 1 (2 ^ m - 1) % 2 ^ (m + 1) = (2 ^ (m + 1) - 1) % 2 ^ (m + 1) := by
  apply mod_of_Phi_mod
  rw [Phi_two_pow_sub_one_mod]
  have h : Phi (orbit 1 (2 ^ m - 1)) = orbit 1 (2 ^ m) := by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ m = k + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
    rw [hk, Nat.add_sub_cancel]
    rfl
  rw [h, orbit_two_pow_mod]

/-- **The cycle of `1` modulo `2^n` contains `-1`**: every point of it reaches `2^n - 1`. -/
theorem exists_orbit_allOnes {x n : ℕ} (h : ∃ s, orbit 1 s % 2 ^ n = x % 2 ^ n) :
    ∃ t, orbit x t % 2 ^ n = (2 ^ n - 1) % 2 ^ n := by
  obtain ⟨s, hs⟩ := h
  rcases n with _ | m
  · exact ⟨0, by simp only [pow_zero, Nat.mod_one]⟩
  · have hle : s ≤ s * 2 ^ m + (2 ^ m - 1) :=
      le_trans (Nat.le_mul_of_pos_right s (Nat.two_pow_pos m)) (Nat.le_add_right _ _)
    refine ⟨s * 2 ^ m + (2 ^ m - 1) - s, ?_⟩
    calc orbit x (s * 2 ^ m + (2 ^ m - 1) - s) % 2 ^ (m + 1)
        = orbit (orbit 1 s) (s * 2 ^ m + (2 ^ m - 1) - s) % 2 ^ (m + 1) :=
          orbit_mod hs.symm _
      _ = orbit 1 (s * 2 ^ m + (2 ^ m - 1)) % 2 ^ (m + 1) := by
          rw [← orbit_add, Nat.add_sub_of_le hle]
      _ = orbit (orbit 1 (s * 2 ^ m)) (2 ^ m - 1) % 2 ^ (m + 1) := by rw [orbit_add]
      _ = orbit 1 (2 ^ m - 1) % 2 ^ (m + 1) := orbit_mod (orbit_mul_two_pow_mod 1 m s) _
      _ = (2 ^ (m + 1) - 1) % 2 ^ (m + 1) := orbit_one_pred_mod m

/-- A point whose orbit reaches `2^n - 1` modulo `2^n` lies in the cycle of `1`. -/
theorem exists_orbit_one_of_allOnes {x n t : ℕ}
    (h : orbit x t % 2 ^ n = (2 ^ n - 1) % 2 ^ n) : ∃ s, orbit 1 s % 2 ^ n = x % 2 ^ n := by
  rcases n with _ | m
  · exact ⟨0, by simp only [pow_zero, Nat.mod_one]⟩
  · have h1 : orbit x (t + 1) % 2 ^ (m + 1) = 1 % 2 ^ (m + 1) := by
      show Phi (orbit x t) % _ = _
      rw [Phi_mod h, Phi_two_pow_sub_one_mod]
    have hle : t + 1 ≤ (t + 1) * 2 ^ m := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)
    refine ⟨(t + 1) * 2 ^ m - (t + 1), ?_⟩
    calc orbit 1 ((t + 1) * 2 ^ m - (t + 1)) % 2 ^ (m + 1)
        = orbit (orbit x (t + 1)) ((t + 1) * 2 ^ m - (t + 1)) % 2 ^ (m + 1) :=
          (orbit_mod h1 _).symm
      _ = orbit x ((t + 1) * 2 ^ m) % 2 ^ (m + 1) := by
          rw [← orbit_add, Nat.add_sub_of_le hle]
      _ = x % 2 ^ (m + 1) := orbit_mul_two_pow_mod x m (t + 1)

theorem orbit_mod_period {x n T : ℕ} (h : orbit x T % 2 ^ n = x % 2 ^ n) (t : ℕ) :
    orbit x t % 2 ^ n = orbit x (t % T) % 2 ^ n := by
  have hq : ∀ q, orbit x (T * q) % 2 ^ n = x % 2 ^ n := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, orbit_add, orbit_mod ih, h]
  conv_lhs => rw [← Nat.div_add_mod t T]
  rw [orbit_add]
  exact orbit_mod (hq _) _

theorem testBit_orbit_zero (x : ℕ) : ∀ t, (orbit x t).testBit 0 = x.testBit 0
  | 0 => rfl
  | t + 1 => by
    show (Phi (orbit x t)).testBit 0 = _
    rw [testBit_Phi, testBit_orbit_zero x t]
    simp [low]

/-! ### The orbit closure `K`, its natural and its negative points -/

/-- `y` lies in the orbit closure `K` of the seed (`inK_iff_mem_closure`): every prefix of `y` is
a prefix of a row. -/
def InK (y : ℕ → Bool) : Prop := ∀ n, ∃ t, ∀ j < n, (orbit 1 t).testBit j = y j

/-- The 2-adic integer `-1 - v`: the complement of the binary expansion of `v`. -/
def nbits (v : ℕ) : ℕ → Bool := fun j => !(v.testBit j)

theorem inK_bits_iff (x : ℕ) : InK (bits x) ↔ ∀ n, ∃ s, orbit 1 s % 2 ^ n = x % 2 ^ n :=
  forall_congr' fun _ => exists_congr fun _ => testBit_agree_iff_mod

theorem inK_row (r : ℕ) : InK (bits (orbit 1 r)) := fun _ => ⟨r, fun _ _ => rfl⟩

/-- `-1` is in `K`: it is the row before the seed, `Φ(-1) = 1`. -/
theorem inK_neg_one : InK (nbits 0) := by
  intro n
  obtain ⟨t, ht⟩ := exists_orbit_allOnes (x := 1) (n := n) ⟨0, rfl⟩
  refine ⟨t, fun j hj => ?_⟩
  rw [testBit_agree_iff_mod.2 ht j hj, Nat.testBit_two_pow_sub_one]
  simp [nbits, hj]

theorem not_inK_bits_zero : ¬ InK (bits 0) := by
  intro h
  obtain ⟨t, ht⟩ := h 1
  have := ht 0 (by omega)
  rw [testBit_orbit_zero] at this
  simp [bits] at this

theorem inK_G {y : ℕ → Bool} (hy : InK y) : InK (G y) := by
  intro n
  obtain ⟨t, ht⟩ := hy n
  refine ⟨t + 1, fun j hj => ?_⟩
  have := (agree_G_iff (bits (orbit 1 t)) y n).2 ht j hj
  rw [G_bits] at this
  exact this

theorem inK_Ginv {y : ℕ → Bool} (hy : InK y) : InK (Ginv y) := by
  intro n
  obtain ⟨t, ht⟩ := hy n
  have hmod : orbit 1 (t + 2 ^ n) % 2 ^ n = orbit 1 t % 2 ^ n := by
    rw [orbit_add]
    exact mod_two_pow_of_le (Nat.le_succ n) (orbit_two_pow_mod _ n)
  have hag : ∀ j < n, bits (orbit 1 (t + 2 ^ n)) j = y j := fun j hj => by
    rw [← ht j hj]
    exact testBit_agree_iff_mod.2 hmod j hj
  obtain ⟨s, hs⟩ : ∃ s, t + 2 ^ n = s + 1 :=
    ⟨t + 2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  rw [hs] at hag
  refine ⟨s, fun j hj => ?_⟩
  have hG : bits (orbit 1 (s + 1)) = G (bits (orbit 1 s)) := (G_bits _).symm
  rw [hG] at hag
  have hag' : ∀ j < n, G (bits (orbit 1 s)) j = G (Ginv y) j := fun j hj => by
    rw [hag j hj, G_Ginv]
  exact (agree_G_iff _ _ n).1 hag' j hj

/-- A sequence that ends in zeros is the expansion of a natural number. -/
theorem exists_bits_of_eventually_false :
    ∀ (N : ℕ) (y : ℕ → Bool), (∀ j, N ≤ j → y j = false) → ∃ x, bits x = y
  | 0, y, h => ⟨0, funext fun j => by simp [bits, h j (Nat.zero_le j)]⟩
  | N + 1, y, h => by
    obtain ⟨x, hx⟩ := exists_bits_of_eventually_false N (fun j => y (j + 1))
      (fun j hj => h (j + 1) (by omega))
    refine ⟨2 * x + (if y 0 then 1 else 0), funext fun j => ?_⟩
    rcases j with _ | j
    · cases y 0 <;> simp [bits, Nat.testBit_zero]
    · simp only [bits, Nat.testBit_add_one]
      have : (2 * x + (if y 0 then 1 else 0)) / 2 = x := by split <;> omega
      rw [this]
      exact congrFun hx j

/-- A sequence that ends in ones from `N` on is a negative integer `-1 - v` with `v < 2^N`. -/
theorem exists_nbits_of_eventually_true (N : ℕ) (y : ℕ → Bool) (h : ∀ j, N ≤ j → y j = true) :
    ∃ v, v < 2 ^ N ∧ nbits v = y := by
  obtain ⟨v, hv⟩ := exists_bits_of_eventually_false N (fun j => !(y j))
    (fun j hj => by simp [h j hj])
  refine ⟨v, Nat.lt_pow_two_of_testBit v fun i hi => ?_, funext fun j => ?_⟩
  · have := congrFun hv i
    simp only [bits] at this
    rw [this, h i hi]
    rfl
  · have := congrFun hv j
    simp only [bits] at this
    simp [nbits, this]

theorem nbits_ne_bits (v w : ℕ) : nbits v ≠ bits w := by
  intro h
  have h1 := congrFun h (v + w)
  have hv : v.testBit (v + w) = false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hw : w.testBit (v + w) = false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega)))
  simp [nbits, bits, hv, hw] at h1

theorem nbits_injective {v w : ℕ} (h : nbits v = nbits w) : v = w :=
  Nat.eq_of_testBit_eq fun j => by simpa [nbits] using congrFun h j

/-- `Φ(-1) = 1`. -/
theorem G_nbits_zero : G (nbits 0) = bits 1 := by
  funext j
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => simp [G, nbits, bits, testBit_one]

/-- `Φ` maps the negative integer `-1 - v` to a natural number. -/
theorem G_nbits_eventually_false (v : ℕ) : ∀ j, v + 2 ≤ j → G (nbits v) j = false := by
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have h : ∀ i, v ≤ i → nbits v i = true := fun i hi => by
    simp [nbits, Nat.testBit_lt_two_pow
      (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hi))]
  simp only [G, h (k + 2) (by omega), h (k + 1) (by omega), h k (by omega)]
  rfl

theorem Phi_zero : Phi 0 = 0 := rfl

/-- **`Φ⁻¹` of a natural number is a natural number or a negative integer.** For `x < 2^N` the
inverse obeys `y_j = y_{j-1} ∨ y_{j-2}` from `j = N` on, so it is constant from `N` on. -/
theorem Ginv_bits_cases (x N : ℕ) (hx : x < 2 ^ N) :
    (∃ z, Ginv (bits x) = bits z) ∨ (∃ v, v < 2 ^ N ∧ Ginv (bits x) = nbits v) := by
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  · interval_cases x
    · left
      refine ⟨0, ?_⟩
      have : G (bits 0) = bits 0 := by rw [G_bits, Phi_zero]
      conv_lhs => rw [← this]
      exact funext (Ginv_G_apply _)
    · right
      refine ⟨0, Nat.two_pow_pos N, ?_⟩
      rw [← G_nbits_zero]
      exact funext (Ginv_G_apply _)
  · have hN : 2 ≤ N := by
      by_contra hN
      push Not at hN
      interval_cases N <;> omega
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    set y := Ginv (bits x) with hy
    have hz : ∀ j, M + 2 ≤ j → bits x j = false := fun j hj =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj))
    have hrec : ∀ j, M ≤ j → y (j + 2) = (y (j + 1) || y j) := fun j hj => by
      rw [hy, Ginv_add_two, hz (j + 2) (by omega), Bool.false_xor]
    set c := (y (M + 1) || y M) with hc
    have hpair : ∀ k, y (M + 2 + k) = c ∧ y (M + 2 + k + 1) = c := by
      intro k
      induction k with
      | zero =>
        have h0 : y (M + 2) = c := hrec M le_rfl
        refine ⟨h0, ?_⟩
        have h1 : y (M + 3) = (y (M + 2) || y (M + 1)) := hrec (M + 1) (by omega)
        rw [show M + 2 + 0 + 1 = M + 3 by omega, h1, h0, hc]
        cases y (M + 1) <;> cases y M <;> rfl
      | succ k ih =>
        refine ⟨by rw [show M + 2 + (k + 1) = M + 2 + k + 1 by omega]; exact ih.2, ?_⟩
        rw [show M + 2 + (k + 1) + 1 = M + 2 + k + 2 by omega, hrec (M + 2 + k) (by omega),
          ih.2, ih.1, Bool.or_self]
    have hconst : ∀ j, M + 2 ≤ j → y j = c := fun j hj => by
      obtain ⟨k, rfl⟩ : ∃ k, j = M + 2 + k := ⟨j - (M + 2), by omega⟩
      exact (hpair k).1
    cases hcv : c
    · left
      have hM1 : y (M + 1) = false := by
        have := hcv; rw [hc] at this; cases h : y (M + 1) <;> simp_all
      have hM0 : y M = false := by
        have := hcv; rw [hc] at this; cases h : y M <;> simp_all
      obtain ⟨z, hz'⟩ := exists_bits_of_eventually_false M y fun j hj => by
        rcases Nat.lt_or_ge j (M + 2) with hj2 | hj2
        · rcases (show j = M ∨ j = M + 1 by omega) with rfl | rfl
          · exact hM0
          · exact hM1
        · rw [hconst j hj2, hcv]
      exact ⟨z, hz'.symm⟩
    · right
      obtain ⟨v, hv, hv'⟩ := exists_nbits_of_eventually_true (M + 2) y fun j hj => by
        rw [hconst j hj, hcv]
      exact ⟨v, hv, hv'.symm⟩

/-! ### Rowland's `ι` -/

/-- Rowland's `ι_x(t)` in the frame of the right edge: the number of trailing ones of `Φ^t(x)`,
the black cells at the right edge of row `t` of the finite configuration `x`. -/
def iota (x t : ℕ) : ℕ := ones (orbit x t)

/-- Eventually periodic, in the form of `Rule30Jen.EventuallyPeriodic`. -/
def EventuallyPeriodicNat (f : ℕ → ℕ) : Prop := ∃ T P, 0 < P ∧ ∀ t, T ≤ t → f (t + P) = f t

theorem le_iota_iff {x t n : ℕ} : n ≤ iota x t ↔ orbit x t % 2 ^ n = (2 ^ n - 1) % 2 ^ n := by
  rw [iota, le_ones_iff, ← testBit_agree_iff_mod]
  constructor
  · intro h j hj
    rw [h j hj, Nat.testBit_two_pow_sub_one, decide_eq_true hj]
  · intro h j hj
    rw [h j hj, Nat.testBit_two_pow_sub_one, decide_eq_true hj]

/-- If `x ∈ K`, the orbit of `x` returns near `-1`: `ι_x` is unbounded. -/
theorem iota_unbounded {x : ℕ} (hx : InK (bits x)) (n : ℕ) : ∃ t, n ≤ iota x t := by
  obtain ⟨t, ht⟩ := exists_orbit_allOnes ((inK_bits_iff x).1 hx n)
  exact ⟨t, le_iota_iff.2 ht⟩

/-- If `x ∉ K`, `ι_x` is periodic, with period `2^n` for a level `n` that separates `x` from
`K`. -/
theorem iota_periodic {x : ℕ} (hx : ¬ InK (bits x)) :
    ∃ p, 0 < p ∧ Function.Periodic (iota x) p := by
  rw [inK_bits_iff] at hx
  push Not at hx
  obtain ⟨n, hn⟩ := hx
  have hlow : ∀ t, ∃ j < n, (orbit x t).testBit j = false := by
    intro t
    by_contra hall
    push Not at hall
    have h1 : orbit x t % 2 ^ n = (2 ^ n - 1) % 2 ^ n := by
      rw [← le_iota_iff, iota, le_ones_iff]
      intro j hj
      simpa using hall j hj
    obtain ⟨s, hs⟩ := exists_orbit_one_of_allOnes h1
    exact hn s hs
  refine ⟨2 ^ n, Nat.two_pow_pos n, fun t => ?_⟩
  have hmod : orbit x (t + 2 ^ n) % 2 ^ n = orbit x t % 2 ^ n := by
    rw [orbit_add]
    exact mod_two_pow_of_le (Nat.le_succ n) (orbit_two_pow_mod _ n)
  exact (ones_eq_of_agree (hlow t) (testBit_agree_iff_mod.2 hmod.symm)).symm

theorem exists_bound_lt (f : ℕ → ℕ) : ∀ N, ∃ M, ∀ t < N, f t ≤ M
  | 0 => ⟨0, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | N + 1 => by
    obtain ⟨M, hM⟩ := exists_bound_lt f N
    refine ⟨max M (f N), fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | rfl
    · exact le_max_of_le_left (hM t h)
    · exact le_max_right _ _

theorem bounded_of_eventuallyPeriodic {f : ℕ → ℕ} (h : EventuallyPeriodicNat f) :
    ∃ M, ∀ t, f t ≤ M := by
  obtain ⟨T, P, hP, hper⟩ := h
  have hg : Function.Periodic (fun k => f (T + k)) P := fun k => by
    show f (T + (k + P)) = f (T + k)
    rw [← Nat.add_assoc]
    exact hper _ (Nat.le_add_right T k)
  obtain ⟨M1, hM1⟩ := exists_bound_lt f T
  obtain ⟨M2, hM2⟩ := exists_bound_lt (fun k => f (T + k)) P
  refine ⟨max M1 M2, fun t => ?_⟩
  by_cases ht : t < T
  · exact le_max_of_le_left (hM1 t ht)
  · obtain ⟨k, rfl⟩ : ∃ k, t = T + k := ⟨t - T, by omega⟩
    have h1 : f (T + k) = f (T + k % P) := (hg.map_mod_nat k).symm
    rw [h1]
    exact le_max_of_le_right (hM2 _ (Nat.mod_lt k hP))

/-- **`ι_x` is eventually periodic iff `x ∉ K`.** -/
theorem iota_eventuallyPeriodic_iff (x : ℕ) : EventuallyPeriodicNat (iota x) ↔ ¬ InK (bits x) := by
  constructor
  · intro h hx
    obtain ⟨M, hM⟩ := bounded_of_eventuallyPeriodic h
    obtain ⟨t, ht⟩ := iota_unbounded hx (M + 1)
    have := hM t
    omega
  · intro hx
    obtain ⟨p, hp, hper⟩ := iota_periodic hx
    exact ⟨0, p, hp, fun t _ => hper t⟩

/-- **`ι_x` is periodic iff `x ∉ K`.** -/
theorem iota_periodic_iff (x : ℕ) :
    (∃ p, 0 < p ∧ Function.Periodic (iota x) p) ↔ ¬ InK (bits x) := by
  constructor
  · rintro ⟨p, hp, hper⟩
    exact (iota_eventuallyPeriodic_iff x).1 ⟨0, p, hp, fun t _ => hper t⟩
  · exact iota_periodic

/-! ### Conjecture 1 and its equivalent forms -/

/-- `x` is a row of the single seed. -/
def IsRow (x : ℕ) : Prop := ∃ r, orbit 1 r = x

/-- **Rowland's Conjecture 1** [Row06, §3], in the frame of the right edge: a central row with
white tails whose sequence `ι` is not periodic is a row of the seed. -/
def Conjecture1 : Prop := ∀ x : ℕ, (¬ ∃ p, 0 < p ∧ Function.Periodic (iota x) p) → IsRow x

/-- The same statement, with eventually periodic in place of periodic. -/
theorem conjecture1_iff_eventually :
    Conjecture1 ↔ ∀ x : ℕ, ¬ EventuallyPeriodicNat (iota x) → IsRow x := by
  simp only [Conjecture1, iota_periodic_iff, iota_eventuallyPeriodic_iff]

/-- **Conjecture 1 iff the natural numbers in `K` are the rows.** -/
theorem conjecture1_iff_nat : Conjecture1 ↔ ∀ x : ℕ, InK (bits x) → IsRow x := by
  simp only [Conjecture1, iota_periodic_iff, not_not]

theorem nat_imp_neg (h : ∀ x : ℕ, InK (bits x) → IsRow x) :
    ∀ v : ℕ, InK (nbits v) → v = 0 := by
  intro v hv
  obtain ⟨u, hu⟩ := exists_bits_of_eventually_false (v + 2) (G (nbits v))
    (G_nbits_eventually_false v)
  obtain ⟨r, hr⟩ := h u (by rw [hu]; exact inK_G hv)
  rw [← hr] at hu
  rcases r with _ | r
  · have : G (nbits v) = G (nbits 0) := by
      rw [← hu, G_nbits_zero]
      rfl
    exact nbits_injective (G_bijective.1 this)
  · have : G (bits (orbit 1 r)) = G (nbits v) := by
      rw [G_bits]
      exact hu
    exact absurd (G_bijective.1 this).symm (nbits_ne_bits v _)

/-- **The finite step.** If `-1` is the only negative integer `-1 - v` of `K` with `v < 2^Q`, then
every natural number `x < 2^Q` in `K` is a row. -/
theorem neg_imp_nat_below (Q : ℕ) (h : ∀ v, v < 2 ^ Q → InK (nbits v) → v = 0) :
    ∀ x, x < 2 ^ Q → InK (bits x) → IsRow x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hxQ hx
    rcases Ginv_bits_cases x Q hxQ with ⟨z, hz⟩ | ⟨v, hvQ, hv⟩
    · have hxz : x = Phi z := by
        apply Nat.eq_of_testBit_eq
        intro j
        have := congrFun (G_Ginv (bits x)) j
        rw [hz, G_bits] at this
        exact this.symm
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [Phi_zero] at hxz
        subst hxz
        exact not_inK_bits_zero hx
      have hzx : z < x := hxz ▸ TFunctionCycles.lt_Phi hz0
      obtain ⟨r, hr⟩ := ih z hzx (lt_trans hzx hxQ) (by rw [← hz]; exact inK_Ginv hx)
      exact ⟨r + 1, by rw [hxz, ← hr]; rfl⟩
    · have hv0 := h v hvQ (by rw [← hv]; exact inK_Ginv hx)
      subst hv0
      refine ⟨0, Nat.eq_of_testBit_eq fun j => ?_⟩
      have := congrFun (G_Ginv (bits x)) j
      rw [hv, G_nbits_zero] at this
      exact this

theorem neg_imp_nat (h : ∀ v : ℕ, InK (nbits v) → v = 0) : ∀ x : ℕ, InK (bits x) → IsRow x :=
  fun x => neg_imp_nat_below x (fun v _ => h v) x Nat.lt_two_pow_self

/-- **Conjecture 1 iff `-1` is the only negative integer in `K`.** -/
theorem conjecture1_iff_neg : Conjecture1 ↔ ∀ v : ℕ, InK (nbits v) → v = 0 :=
  conjecture1_iff_nat.trans ⟨nat_imp_neg, neg_imp_nat⟩

/-- **The integer points of the odometer.** Conjecture 1 iff the integers in `K` are exactly the
rows and `-1`. -/
theorem conjecture1_iff_integer_points :
    Conjecture1 ↔ (∀ x : ℕ, InK (bits x) ↔ IsRow x) ∧ (∀ v : ℕ, InK (nbits v) ↔ v = 0) := by
  constructor
  · intro h
    refine ⟨fun x => ⟨conjecture1_iff_nat.1 h x, ?_⟩, fun v => ⟨conjecture1_iff_neg.1 h v, ?_⟩⟩
    · rintro ⟨r, rfl⟩
      exact inK_row r
    · rintro rfl
      exact inK_neg_one
  · intro h
    exact conjecture1_iff_nat.2 fun x => (h.1 x).1

/-- In every row, the black run just left of a white cell at `w` has fewer than `L` cells. -/
def RunBound (w L : ℕ) : Prop :=
  ∀ t, (orbit 1 t).testBit w = false → ∃ i < L, (orbit 1 t).testBit (w + 1 + i) = false

/-- **Bounded runs and negative integers, level by level.** The runs after the white cells at
`w < Q` are bounded iff `-1` is the only negative integer `-1 - v` of `K` with `v < 2^Q`. -/
theorem runBound_iff_below (Q : ℕ) :
    (∀ w < Q, ∃ L, RunBound w L) ↔ ∀ v, v < 2 ^ Q → InK (nbits v) → v = 0 := by
  constructor
  · intro h v hvQ hv
    by_contra hv0
    obtain ⟨w, hw, hw'⟩ := Nat.exists_most_significant_bit hv0
    have hwQ : w < Q := by
      by_contra hwQ
      push Not at hwQ
      have h1 := Nat.ge_two_pow_of_testBit hw
      have h2 : 2 ^ Q ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hwQ
      omega
    obtain ⟨L, hL⟩ := h w hwQ
    obtain ⟨t, ht⟩ := hv (w + 1 + L)
    have hwt : (orbit 1 t).testBit w = false := by
      rw [ht w (by omega)]
      simp [nbits, hw]
    obtain ⟨i, hi, hfalse⟩ := hL t hwt
    rw [ht (w + 1 + i) (by omega)] at hfalse
    simp [nbits, hw' (w + 1 + i) (by omega)] at hfalse
  · intro h w hwQ
    by_contra hnone
    push Not at hnone
    have hL : ∀ L, ∃ t, (orbit 1 t).testBit w = false ∧
        ∀ i < L, (orbit 1 t).testBit (w + 1 + i) = true := by
      intro L
      have := hnone L
      simp only [RunBound, not_forall, not_exists, not_and, Bool.not_eq_false] at this
      obtain ⟨t, ht, hi⟩ := this
      exact ⟨t, ht, hi⟩
    -- pigeonhole on the bits below `w`
    have hp : ∃ p, p < 2 ^ w ∧ ∀ L, ∃ t, orbit 1 t % 2 ^ w = p ∧
        (orbit 1 t).testBit w = false ∧ ∀ i < L, (orbit 1 t).testBit (w + 1 + i) = true := by
      by_contra hno
      push Not at hno
      choose! Lp hLp using hno
      obtain ⟨M, hM⟩ := exists_bound_lt Lp (2 ^ w)
      obtain ⟨t, ht1, ht2⟩ := hL M
      have hp : orbit 1 t % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
      obtain ⟨i, hi, hfalse⟩ := hLp _ hp t rfl ht1
      exact hfalse (ht2 i (lt_of_lt_of_le hi (hM _ hp)))
    obtain ⟨p, hpw, hpL⟩ := hp
    have hpj : ∀ j, w ≤ j → p.testBit j = false := fun j hj =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hpw (Nat.pow_le_pow_right (by norm_num) hj))
    set v := (2 ^ (w + 1) - 1) ^^^ p with hvdef
    have hvbit : ∀ j, v.testBit j = (decide (j < w + 1) ^^ p.testBit j) := fun j => by
      rw [hvdef, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have hv0 : v ≠ 0 := by
      intro h0
      have := hvbit w
      rw [h0, Nat.zero_testBit, hpj w le_rfl] at this
      simp at this
    have hvQ : v < 2 ^ Q := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [hvbit, hpj i (by omega)]
      simp
      omega
    apply hv0 (h v hvQ ?_)
    intro n
    obtain ⟨t, htp, htw, hti⟩ := hpL n
    refine ⟨t, fun j hj => ?_⟩
    simp only [nbits, hvbit]
    rcases Nat.lt_trichotomy j w with hjw | rfl | hjw
    · have : (orbit 1 t).testBit j = p.testBit j := by
        rw [← htp, Nat.testBit_mod_two_pow]
        simp [hjw]
      rw [this]
      simp [show j < w + 1 by omega]
    · rw [htw, hpj j le_rfl]
      simp
    · have := hti (j - w - 1) (by omega)
      rw [show w + 1 + (j - w - 1) = j by omega] at this
      rw [this, hpj j (by omega)]
      simp
      omega

/-- **Conjecture 1 iff the black runs after each white cell are bounded.** -/
theorem conjecture1_iff_runs : Conjecture1 ↔ ∀ w, ∃ L, RunBound w L := by
  rw [conjecture1_iff_neg]
  constructor
  · intro h w
    exact (runBound_iff_below (w + 1)).2 (fun v _ => h v) w (Nat.lt_succ_self w)
  · intro h v
    exact (runBound_iff_below v).1 (fun w _ => h w) v Nat.lt_two_pow_self

/-- **The finite form.** Bounded runs after the white cells at every `w < Q` give Conjecture 1 for
every central part of at most `Q` cells. -/
theorem conjecture1_below (Q : ℕ) (h : ∀ w < Q, ∃ L, RunBound w L) (x : ℕ) (hx : x < 2 ^ Q)
    (hper : ¬ ∃ p, 0 < p ∧ Function.Periodic (iota x) p) : IsRow x := by
  rw [iota_periodic_iff, not_not] at hper
  exact neg_imp_nat_below Q ((runBound_iff_below Q).1 h) x hx hper

/-! ### `InK` is the orbit closure -/

/-- `InK` is membership in the closure of the rows in `{0,1}^ℕ`. -/
theorem inK_iff_mem_closure (y : ℕ → Bool) : InK y ↔ y ∈ closure (Set.range Odometer.row) := by
  have hrow : ∀ t j, Odometer.row t j = (orbit 1 t).testBit j := fun t j => by
    rw [← bits_orbit_one]
    rfl
  rw [mem_closure_iff]
  constructor
  · intro hy o ho hyo
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 ho y hyo
    obtain ⟨t, ht⟩ := hy (I.sup id + 1)
    refine ⟨Odometer.row t, hIu ?_, t, rfl⟩
    intro j hj
    have hjlt : j < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
    rw [hrow, ht j hjlt]
    exact (hu j hj).2
  · intro h n
    have ho : IsOpen ((Set.Iio n).pi fun j => ({y j} : Set Bool)) :=
      isOpen_set_pi (Set.finite_Iio n) fun _ _ => isOpen_discrete _
    obtain ⟨_, hz, t, rfl⟩ := h _ ho fun j _ => Set.mem_singleton _
    exact ⟨t, fun j hj => by rw [← hrow]; exact hz j hj⟩

/-- `InK` is membership in the odometer `ψ 1 (ℤ₂)`. -/
theorem inK_iff_mem_range_ψ (y : ℕ → Bool) : InK y ↔ y ∈ Set.range (ψ 1) := by
  rw [range_seed]
  exact inK_iff_mem_closure y

/-! ### The open question of `Rule30FrozenRuler` -/

/-- `Rule30FrozenRuler.T` is `G`: both are `Φ` on edge codes. -/
theorem frozenRuler_T (c : ℕ → Bool) : Ruliology.CellularAutomata.Rule30FrozenRuler.T c = G c := by
  funext j
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => rfl

/-- The single cell's edge code at time `s` in `Rule30FrozenRuler` is the expansion of `Φ^s(1)`. -/
theorem frozenRuler_orbit (s : ℕ) :
    Ruliology.CellularAutomata.Rule30FrozenRuler.orbit s = bits (orbit 1 s) := by
  induction s with
  | zero =>
    funext k
    show decide (k = 0) = (1 : ℕ).testBit k
    rw [testBit_one]
  | succ s ih =>
    show Ruliology.CellularAutomata.Rule30FrozenRuler.T
        (Ruliology.CellularAutomata.Rule30FrozenRuler.orbit s) = bits (Phi (orbit 1 s))
    rw [ih, frozenRuler_T, G_bits]

/-- `InK` is infinite depth in `Rule30FrozenRuler`: agreement with the single cell's orbit at
every depth. -/
theorem inK_iff_frozenRuler (y : ℕ → Bool) :
    InK y ↔ ∀ k, ∃ s, Ruliology.CellularAutomata.Rule30FrozenRuler.AgreeBelow k
      (Ruliology.CellularAutomata.Rule30FrozenRuler.orbit s) y := by
  refine forall_congr' fun k => exists_congr fun s => ?_
  rw [frozenRuler_orbit]
  exact Iff.rfl

/-- **Rowland's Conjecture 1 is the open question of `Rule30FrozenRuler`**: a finite row whose
edge code agrees with the single cell's orbit at every depth (the first case of
`depth_dichotomy`) is a row of the single cell. -/
theorem conjecture1_iff_frozenRuler : Conjecture1 ↔ ∀ x : ℕ,
    (∀ k, ∃ s, Ruliology.CellularAutomata.Rule30FrozenRuler.AgreeBelow k
      (Ruliology.CellularAutomata.Rule30FrozenRuler.orbit s) (bits x)) →
    ∃ r, Ruliology.CellularAutomata.Rule30FrozenRuler.orbit r = bits x := by
  rw [conjecture1_iff_nat]
  refine forall_congr' fun x => imp_congr (inK_iff_frozenRuler _) ?_
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, frozenRuler_orbit r⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, Nat.eq_of_testBit_eq fun j => ?_⟩
    rw [frozenRuler_orbit] at hr
    exact congrFun hr j

/-! ### A kernel certificate -/

/-- One step of `Φ` modulo `2^J`, written with kernel-accelerated operations; `mask = 2^J - 1`. -/
def stepK (mask x : ℕ) : ℕ :=
  Nat.land (Nat.xor x (Nat.lor (Nat.shiftLeft x 1) (Nat.shiftLeft x 2))) mask

theorem stepK_eq (J x : ℕ) : stepK (2 ^ J - 1) x = Phi x % 2 ^ J := by
  have h1 : Nat.shiftLeft x 1 = 2 * x := by
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    ring
  have h2 : Nat.shiftLeft x 2 = 4 * x := by
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    ring
  unfold stepK Phi
  rw [h1, h2]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- `n` steps of `Φ` modulo `2^J` from `x` (`mask = 2^J - 1`). Every value must be `mask` or below
`lo`; the result is the end point, or `none`. -/
noncomputable def walk (mask lo : ℕ) (n : ℕ) : ℕ → Option ℕ :=
  Nat.rec (motive := fun _ => ℕ → Option ℕ) (fun x => some x)
    (fun _ ih x => cond (Nat.beq x mask || Nat.blt x lo) (ih (stepK mask x)) none) n

/-- Walks of `S` steps through the checkpoints `cs`; the result is the last checkpoint, or
`none`. -/
noncomputable def chain (mask lo S : ℕ) : ℕ → List ℕ → Option ℕ
  | x, [] => some x
  | x, y :: rest => cond (walk mask lo S x == some y) (chain mask lo S y rest) none

theorem walk_succ (mask lo n x : ℕ) : walk mask lo (n + 1) x =
    cond (Nat.beq x mask || Nat.blt x lo) (walk mask lo n (stepK mask x)) none := rfl

theorem walk_sound {J lo : ℕ} (hlo : lo ≤ 2 ^ J) : ∀ (n x y : ℕ),
    walk (2 ^ J - 1) lo n x = some y →
    (∀ k < n, orbit x k % 2 ^ J = 2 ^ J - 1 ∨ orbit x k % 2 ^ J < lo) ∧
      orbit x n % 2 ^ J = y % 2 ^ J
  | 0, x, y, h => by
    have : x = y := Option.some.inj h
    subst this
    exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), rfl⟩
  | n + 1, x, y, h => by
    rw [walk_succ] at h
    cases hc : (Nat.beq x (2 ^ J - 1) || Nat.blt x lo)
    · rw [hc] at h
      exact absurd h (by simp)
    · rw [hc, Bool.cond_true, stepK_eq] at h
      have hx : x = 2 ^ J - 1 ∨ x < lo := by simpa using hc
      have hxJ : x < 2 ^ J := by have := Nat.two_pow_pos J; omega
      obtain ⟨h1, h2⟩ := walk_sound hlo n _ y h
      have hshift : ∀ k, orbit (Phi x % 2 ^ J) k % 2 ^ J = orbit x (k + 1) % 2 ^ J := fun k => by
        rw [orbit_succ']
        exact orbit_mod (Nat.mod_mod _ _) k
      refine ⟨fun k hk => ?_, ?_⟩
      · rcases k with _ | k
        · show x % 2 ^ J = _ ∨ x % 2 ^ J < lo
          rw [Nat.mod_eq_of_lt hxJ]
          exact hx
        · rw [← hshift]
          exact h1 k (by omega)
      · rw [← hshift]
        exact h2

theorem chain_sound {J lo S : ℕ} (hlo : lo ≤ 2 ^ J) : ∀ (cs : List ℕ) (x z : ℕ),
    chain (2 ^ J - 1) lo S x cs = some z →
    (∀ k < S * cs.length, orbit x k % 2 ^ J = 2 ^ J - 1 ∨ orbit x k % 2 ^ J < lo) ∧
      orbit x (S * cs.length) % 2 ^ J = z % 2 ^ J
  | [], x, z, h => by
    have : x = z := Option.some.inj h
    subst this
    exact ⟨fun k hk => absurd hk (by simp), rfl⟩
  | y :: rest, x, z, h => by
    simp only [chain] at h
    cases hc : (walk (2 ^ J - 1) lo S x == some y)
    · rw [hc] at h
      exact absurd h (by simp)
    · rw [hc, Bool.cond_true] at h
      have hw : walk (2 ^ J - 1) lo S x = some y := beq_iff_eq.1 hc
      obtain ⟨a1, a2⟩ := walk_sound hlo S x y hw
      obtain ⟨b1, b2⟩ := chain_sound hlo rest y z h
      have hjoin : ∀ k, orbit x (S + k) % 2 ^ J = orbit y k % 2 ^ J := fun k => by
        rw [orbit_add]
        exact orbit_mod a2 k
      rw [List.length_cons, Nat.mul_succ]
      refine ⟨fun k hk => ?_, ?_⟩
      · by_cases hkS : k < S
        · exact a1 k hkS
        · obtain ⟨k', rfl⟩ : ∃ k', k = S + k' := ⟨k - S, by omega⟩
          rw [hjoin]
          generalize S * rest.length = P at hk b1
          exact b1 k' (by omega)
      · rw [Nat.add_comm, hjoin]
        exact b2

/-- Two chains of checkpoints join: the second starts where the first ends. This lets a long
certificate be checked in parts, each part its own kernel check. -/
theorem chain_append {mask lo S : ℕ} : ∀ (cs₁ cs₂ : List ℕ) (x y z : ℕ),
    chain mask lo S x cs₁ = some y → chain mask lo S y cs₂ = some z →
    chain mask lo S x (cs₁ ++ cs₂) = some z
  | [], cs₂, x, y, z, h₁, h₂ => by
    have : x = y := Option.some.inj h₁
    subst this
    simpa using h₂
  | c :: rest, cs₂, x, y, z, h₁, h₂ => by
    simp only [chain, List.cons_append] at h₁ ⊢
    cases hc : (walk mask lo S x == some c)
    · rw [hc] at h₁
      exact absurd h₁ (by simp)
    · rw [hc, Bool.cond_true] at h₁
      exact chain_append rest cs₂ c y z h₁ h₂

/-- A number below `2^J - 2^Q` has a white cell among the bits `Q, …, J - 1`. -/
theorem exists_high_bit_false {e J Q : ℕ} (hQJ : Q ≤ J) (he : e < 2 ^ J - 2 ^ Q) :
    ∃ j, Q ≤ j ∧ j < J ∧ e.testBit j = false := by
  by_contra hall
  push Not at hall
  have hdiv : 2 ^ (J - Q) - 1 ≤ e / 2 ^ Q := by
    have hm : (e / 2 ^ Q) % 2 ^ (J - Q) = (2 ^ (J - Q) - 1) % 2 ^ (J - Q) := by
      apply testBit_agree_iff_mod.1
      intro j hj
      rw [Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hj]
      simpa using hall (j + Q) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)] at hm
    calc 2 ^ (J - Q) - 1 = (e / 2 ^ Q) % 2 ^ (J - Q) := hm.symm
      _ ≤ e / 2 ^ Q := Nat.mod_le _ _
  have h1 : 2 ^ Q * (2 ^ (J - Q) - 1) ≤ e :=
    le_trans (Nat.mul_le_mul_left _ hdiv) (Nat.mul_div_le e (2 ^ Q))
  have h2 : 2 ^ Q * (2 ^ (J - Q) - 1) = 2 ^ J - 2 ^ Q := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' hQJ]
  omega

/-- **From a cycle certificate to bounded runs.** If every row modulo `2^J` is `-1` or below
`2^J - 2^Q`, then for `w < Q` a white cell at `w` is followed by a white cell below `J`. -/
theorem runBound_of_cycle {J Q : ℕ} (hQJ : Q ≤ J)
    (h : ∀ t, orbit 1 t % 2 ^ J = 2 ^ J - 1 ∨ orbit 1 t % 2 ^ J < 2 ^ J - 2 ^ Q) :
    ∀ w < Q, RunBound w (J - w - 1) := by
  intro w hw t ht
  have hbit : ∀ j < J, (orbit 1 t % 2 ^ J).testBit j = (orbit 1 t).testBit j := fun j hj => by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  rcases h t with he | he
  · have h1 := hbit w (by omega)
    rw [he, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : w < J), ht] at h1
    exact absurd h1 (by simp)
  · obtain ⟨j, hQj, hjJ, hj⟩ := exists_high_bit_false hQJ he
    refine ⟨j - w - 1, by omega, ?_⟩
    rw [show w + 1 + (j - w - 1) = j by omega, ← hbit j hjJ]
    exact hj

set_option maxRecDepth 10000 in
/-- Checkpoints `1` to `256` of the cycle of `1` modulo `2^51`, every `2^10` steps. -/
def checkpoints51a : List ℕ := [
  612940285739009, 1040355432595457, 611081101770753, 1070494828724225,
  377318379880449, 439833105268737, 1747203030777857, 659775696142337,
  66826604118017, 927449332318209, 617059696246785, 2201961013182465,
  2069810372411393, 395921359634433, 1358594389835777, 1667271944568833,
  769758131650561, 1119107952934913, 1777800377794561, 1440617930424321,
  2151517830250497, 1692039410352129, 1311933865132033, 90915867721729,
  1024088915050497, 1071073038696449, 64692542242817, 1557784638259201,
  619966852235265, 1103044775247873, 506060561448961, 1921396569538561,
  1998874692550657, 1839150630174721, 1053634531950593, 1750542770503681,
  1569738740203521, 167703977394177, 319487182110721, 1200185661194241,
  1849684708556801, 2039605343813633, 23873173061633, 1249234187714561,
  1983498709630977, 2077624394317825, 1455901168893953, 2142810723581953,
  1244197399035905, 716136941355009, 417154738421761, 1831494314098689,
  106975958401025, 303905980284929, 115115458297857, 1175584088522753,
  2201116112584705, 311860259717121, 223571972456449, 760088952307713,
  125736375549953, 160213554429953, 1810631107805185, 2034096511385601,
  1688262657703937, 536779107074049, 1101463287758849, 1138664549646337,
  797331821690881, 1255670733078529, 1815372751699969, 1321681696063489,
  1115760697016321, 2169897471705089, 628054812524545, 458135571529729,
  822964186513409, 244188755001345, 226097413226497, 543571060981761,
  358540782862337, 518774604169217, 1687640424316929, 1719893883879425,
  1458825504751617, 256077224476673, 1059046190743553, 1113461681553409,
  573289147662337, 813787317796865, 2002032030384129, 1348877428981761,
  59215922069505, 80498961416193, 468677166104577, 36833639530497,
  752028506652673, 117315421077505, 387330485518337, 987481700827137,
  10631252017153, 1621258349314049, 1641100158697473, 573464033361921,
  1196574801657857, 1725145018269697, 918875638071297, 442192652926977,
  2135231314264065, 914341092130817, 46327262085121, 1480904723660801,
  177671120093185, 590792615788545, 1892699342897153, 1921654267576321,
  2136674423275521, 433648352362497, 139304714108929, 2211324041887745,
  2242897554440193, 177719841128449, 1914620855975937, 300493091897345,
  2071871956713473, 1310302717083649, 1029977852084225, 2102266232307713,
  692105122938881, 662123432640513, 549508450615297, 445972224147457,
  421298844991489, 1979149384155137, 1492116333133825, 70437463654401,
  1395036650471425, 127004867297281, 1593426021711873, 908935338917889,
  1410103395745793, 862114289811457, 2141446668812289, 2098280502657025,
  514671434006529, 705691580891137, 1082909029040129, 886464070025217,
  1720509272162305, 82354387288065, 1127215911665665, 1120058751320065,
  628264729051137, 1466897224695809, 1973444728061953, 299943336083457,
  1332450387034113, 1709975193780225, 1077806607892481, 1068175546384385,
  2007670785572865, 2129421699907585, 640218159906817, 492701468327937,
  1015584879804417, 862595326148609, 697719182065665, 2053406684348417,
  2034402662023169, 2065993622880257, 1721519126347777, 431197536649217,
  74746523811841, 1998459557117953, 1499881634004993, 216466351718401,
  1956680933834753, 953631452954625, 1692588226641921, 608837384011777,
  1804621911687169, 1297864491794433, 159095923408897, 1289933297811457,
  1699738810318849, 778053189894145, 1129569553743873, 1490164673150977,
  1489130793992193, 960658019450881, 1942572503138305, 1620680139341825,
  2207232146014209, 1090932967473153, 265834450649089, 1921516828622849,
  647798240313345, 1880193337655297, 733453309968385, 1066594998419457,
  1476400510926849, 313921844019201, 285007184658433, 343786362241025,
  1605816465489921, 200208289890305, 1360793413091329, 1379199898091521,
  1194169619972097, 2040498697011201, 728866284896257, 1042594721169409,
  1115777876885505, 1074113875542017, 1085434469810177, 101910983999489,
  2024644496326657, 681845922463745, 1430285983940609, 1516003196403713,
  1211504107978753, 810574682259457, 758948235837441, 1347451499839489,
  1095076134518785, 1357564537208833, 818339043606529, 1893479282114561,
  1074958507704321, 908774814515201, 2054516530741249, 1022064777494529,
  871119359836161, 1258952088092673, 980448289226753, 1277821490036737,
  754244709777409, 1925891789684737, 1497682610749441, 1735991421304833,
  292020329381889, 388482476277761, 36723715211265, 1948042546642945,
  614950330433537, 1691489654538241, 499944528019457, 1393287390822401,
  1055424996442113, 397622166683649, 1958601321086977, 10222022164481,
  1324204049825793, 720964484595713, 968405200928769, 281474976710657]

set_option maxRecDepth 10000 in
/-- Checkpoints `257` to `512` of the cycle of `1` modulo `2^51`, every `2^10` steps. -/
def checkpoints51b : List ℕ := [
  894415262449665, 1321830409306113, 329606125060097, 226069898592257,
  1221743310012417, 721308081979393, 2028678007488513, 941250672852993,
  348301580828673, 1208924309028865, 1461484626378753, 1920486036471809,
  1225385442279425, 1240346289766401, 514169459703809, 1948746921279489,
  488283154939905, 1400582929645569, 1496325401083905, 1722092907134977,
  1870042853539841, 284664526798849, 1593408841842689, 1498290751275009,
  742613938339841, 226648108564481, 909117472374785, 713359708127233,
  901441828945921, 258619845115905, 1350485491580929, 1639921592827905,
  591499808997377, 1557675653464065, 1335109508661249, 2032017747214337,
  1288263763492865, 2138028814368769, 1163912112242689, 1481660637904897,
  1005259778424833, 632230460260353, 1431248056614913, 967759211003905,
  1702023732920321, 1796149417607169, 1174426192183297, 735435840028673,
  1525672375746561, 2123511824908289, 135679761711105, 2112969290809345,
  388450935111681, 1148330910416897, 396590435008513, 1457059065233409,
  1919641135874049, 593335236427777, 1067996902588417, 1604513882439681,
  407211352260609, 441688531140609, 966206177673217, 63771674411009,
  1406787680993281, 255304130363393, 1945888217890817, 1420139526356993,
  2204706705244161, 974195756367873, 970947821568001, 2166106626195457,
  1397235673726977, 199572634730497, 346579835813889, 739610548240385,
  1104439163224065, 2214513591975937, 1070522343358465, 1387995991113729,
  77065806151681, 1926149487722497, 1406165447606273, 875468953747457,
  51450621198337, 537552201187329, 214621260611585, 1957886611685377,
  291814170951681, 2221162201350145, 594657146830849, 2193302359113729,
  903640852201473, 924923891548161, 187202189393921, 1444208523083777,
  1596453436784641, 398790397788161, 668805462228993, 143056770695169,
  855056182149121, 213883465760769, 796675228565505, 854939010072577,
  2040999731789825, 880720088137729, 1200350614781953, 160717676216321,
  164906477289473, 1195816068841473, 890752192217089, 636479793528833,
  459146096803841, 872267592499201, 2174174319607809, 1640179290865665,
  729299539722241, 152173375651841, 983729644240897, 1366899111755777,
  272572717465601, 459194817839105, 1070195925843969, 19018115186689,
  664497073160193, 1591777693794305, 748502875373569, 1257841302175745,
  1536530053070849, 2069498316193793, 1956883334168577, 1853347107700737,
  139823868280833, 1697674407444481, 1210641356423169, 2040762300628993,
  1676511627182081, 1534379750850561, 1311951045001217, 627460362207233,
  1128628419035137, 580639313100801, 171121831837697, 1253855572525057,
  796146410717185, 987166557601793, 1927333959172097, 42039139893249,
  2001984248872961, 926779317420033, 282790981533697, 275633821188097,
  1472689659183105, 1185422247985153, 1129019797929985, 18468359372801,
  1613925363744769, 302600310226945, 1922231538024449, 223750616252417,
  37345948598273, 159096862932993, 2047593043460097, 211226491617281,
  1297059856515073, 18170396016641, 2105094065618945, 646031800795137,
  1189977731891201, 1784518646169601, 2002994103058433, 712672513359873,
  919171453943809, 591084673564673, 1218406657294337, 1623841235271681,
  2238155910545409, 1798056383086593, 285213343088641, 890312360722433,
  397247028133889, 453439561662465, 440570900119553, 1571408274522113,
  1418263833608193, 496578213183489, 1411044530454529, 82789789597697,
  81755910438913, 679183042740225, 2224047479848961, 776255209209857,
  1362807215882241, 809457990762497, 547309427359745, 2202991805333505,
  1492223170445313, 2161668314365953, 451978333257729, 1911019928551425,
  69025627373569, 1721296727572481, 3532207947777, 1188211292372993,
  1324341488779265, 2170533126864897, 1642268389801985, 534774967959553,
  349744689840129, 633123813457921, 1010341261606913, 1887019651301377,
  834302900174849, 1918538805673985, 241009539678209, 2072235820974081,
  617269612773377, 2089220806017025, 1711760960651265, 671578266271745,
  367079177846785, 1092049658970113, 1603373165969409, 1065976523128833,
  813601157808129, 513139607076865, 2225713927159809, 2174954258825217,
  793483530993665, 1190249791225857, 84191693766657, 177639847362561,
  1715544289968129, 414527157960705, 698973312516097, 1559296466747393,
  1035719686488065, 2207366766395393, 90307727196161, 2017466398015489,
  10545352671233, 1232907406409729, 881148645343233, 2229517523353601,
  896425307144193, 1972964631248897, 218469551308801, 548862460690433,
  773950019731457, 116147189972993, 1677126344376321, 1417596905717761,
  479779119693825, 2128339368148993, 123980270796801, 1688849860263937]

set_option maxRecDepth 10000 in
/-- Checkpoints `513` to `768` of the cycle of `1` modulo `2^51`, every `2^10` steps. -/
def checkpoints51c : List ℕ := [
  1175890239160321, 477405479174145, 1174031055192065, 507544875302913,
  940268333301761, 1002783058690049, 58353170513921, 1222725649563649,
  1755676464381953, 364499378896897, 1180009649668097, 513111152918529,
  380960512147457, 2084771219898369, 795644436414465, 2230221897990145,
  1332708085071873, 556157999513601, 1214850424373249, 2003567883845633,
  462667969986561, 1129089456930817, 748983911710721, 1779765727985665,
  1587038868471809, 508123085275137, 1753542402506753, 994834684837889,
  1182916805656577, 540094821826561, 1069010514870273, 232546709274625,
  1435924739129345, 1276200676753409, 490684578529281, 1187592817082369,
  2132688693624833, 1856553837658113, 882437135532033, 637235707772929,
  160834848292865, 350755483549697, 1712723033325569, 1812184141135873,
  1420548756209665, 1514674440896513, 2018851122315265, 1579860770160641,
  681247445614593, 153186987933697, 2106004598685697, 1268544360677377,
  669925911822337, 1992755840548865, 1803965318561793, 1738534041944065,
  512266252320769, 2000710119981057, 786521925877761, 1323038905729025,
  688686328971265, 1849063414693889, 121781247541249, 1471146557964289,
  2251212611125249, 2225628967337985, 1664413241180161, 575714596225025,
  1360281775112193, 1818620686499841, 1252422798278657, 758731742642177,
  552810743595009, 1606947518283777, 1191004765945857, 2146985431793665,
  260014233092097, 1933038615265281, 789047366647809, 1106521014403073,
  2047390643126273, 2207624464433153, 1124690470895617, 31044023615489,
  2021775458172929, 1944927084740609, 496096237322241, 550511728132097,
  1136239101083649, 250837364375553, 313182170120193, 1911827382403073,
  622165875490817, 1769348821680129, 1031627119525889, 599783592951809,
  1314978460073985, 680265374498817, 950280438939649, 1550431654248449,
  573581205438465, 2184208302735361, 2204050112118785, 1136413986783233,
  1759524755079169, 1162195064848385, 355925684649985, 2131042513190913,
  1572281360842753, 351391138709505, 1735177122349057, 917954770239489,
  740621073514497, 1153742569209857, 1329749389475841, 232804407312385,
  1573724469854209, 2122498212626433, 1828154574372865, 522474181623809,
  1679947601018881, 1866569701392385, 225770995712001, 1989342952161281,
  383022096449537, 747352763662337, 1592927805505537, 413416372043777,
  1255055076360193, 99173479219201, 2238358310879233, 2134822084411393,
  984248798412801, 1416199430733825, 2055066286555137, 633387417075713,
  832086697050113, 689954820718593, 1030476068290561, 1471885292339201,
  847153442324481, 299164336390145, 1578496715390977, 1535330549235713,
  1077621387427841, 1268641534312449, 1645858982461441, 323514116603905,
  1157559318740993, 645304340709377, 1690165865086977, 557108797898753,
  1191214682472449, 903947271274497, 284594867798017, 1988793196347393,
  769500433612801, 1147025240358913, 514856654471169, 505225592963073,
  318820925308929, 440571839643649, 77268206485505, 2181551328591873,
  452634926383105, 1425545279569921, 134769228644353, 1490456730927105,
  345552801759233, 377143762616321, 1158569172926465, 994147490070529,
  1763596384075777, 309609696854017, 936931680583681, 1905316211982337,
  1393730980413441, 390681499533313, 1129638273220609, 45887430590465,
  1241671958265857, 1860814445215745, 1847945783672833, 726983344390145,
  1136788856897537, 1341003143315457, 1692519507165185, 2053114626572289,
  2052080747413505, 1523607972872193, 1379622549716993, 1057730185920513,
  1644282192592897, 1653882920894465, 828784404070401, 232666968358913,
  1210748193734657, 1317243384233985, 170503356547073, 503645044998145,
  2039350464348161, 876871797440513, 847957138079745, 2032636222504961,
  2168766418911233, 763158243311617, 1923743366512641, 1942149851512833,
  631219666550785, 351648836747265, 165916331474945, 1605544674590721,
  552827923464193, 511163922120705, 1648384423231489, 1790760844263425,
  335794636062721, 118895969042433, 1993235937361921, 2078953149825025,
  648554154557441, 1373524635680769, 1321898189258753, 1910401453260801,
  1658026087940097, 794614583787521, 1381288997027841, 1330529328693249,
  1637908461125633, 1471724767936513, 1491566577319937, 1585014730915841,
  308169406414849, 696002134671361, 1543398242648065, 714871536615425,
  1317194663198721, 1362941836263425, 934732657328129, 1173041467883521,
  854970282803201, 951432429699073, 1725573575475201, 259192686379009,
  52000377012225, 1128539701116929, 2188794388283393, 1956237344243713,
  492475043020801, 2086472026947585, 1395651367665665, 573171975585793,
  1887154003247105, 1283914438017025, 405455247507457, 844424930131969]

set_option maxRecDepth 10000 in
/-- Checkpoints `769` to `1024` of the cycle of `1` modulo `2^51`, every `2^10` steps. -/
def checkpoints51d : List ℕ := [
  331465309028353, 758880455884801, 892556078481409, 1914919758856193,
  658793356591105, 1284258035400705, 1465728054067201, 378300719431681,
  911251534249985, 645974355607553, 2024434579800065, 1357536083050497,
  1788335395700737, 1803296243187713, 1077119413125121, 259897061015553,
  1051233108361217, 837632976224257, 933375447662593, 33243046871041,
  1307092900118529, 1973514387062785, 2156358795264001, 2061240704696321,
  179663984918529, 1915497968828417, 346167518953473, 150409754705921,
  338491875524609, 1947469705379841, 787535538159617, 2202871546249217,
  1154449762418689, 994725700042753, 772159555239937, 343167886950401,
  725313810071553, 1575078860947457, 600962158821377, 2044610591326209,
  442309825003521, 69280506839041, 1994198010036225, 1530709164425217,
  13173872656385, 107299557343233, 611476238761985, 1298385793449985,
  2088622329167873, 434661964644353, 698629715132417, 424119430545409,
  2077300795375617, 1711280863838209, 959540388429825, 894109111812097,
  1356691182452737, 30385283006465, 1630946856009729, 2167463835860993,
  2096061212524545, 1004638484561921, 403256224251905, 1752621534674945,
  843837727571969, 818254083784705, 1382938264469505, 1983089479778305,
  1641756751822849, 1537145709789185, 1533897774989313, 1603156672774145,
  834285720305665, 1888422494994433, 909529789235201, 176660594819073,
  1667389116645377, 1651563638554625, 1633472296779777, 825046037692417,
  640015759572993, 1363199534301185, 1969115401027585, 312519000326145,
  1740300481462273, 1100502154608641, 1903471120875521, 269036751421441,
  854764124372993, 532312341086209, 31707193409537, 504452498849793,
  1466590805622785, 361973938126849, 1876052049657857, 881258569662465,
  2159403390205953, 2087640258052097, 1231755415650305, 706006724116481,
  1418006135570433, 1902733326024705, 1359625181986817, 291989056651265,
  352149871525889, 1443670041559041, 637400661360641, 723667629637633,
  1853756337553409, 632866115420161, 327802238795777, 73529840107521,
  2147995957067777, 309317639077889, 485324459343873, 2203129244286977,
  1292249493143553, 715123329073153, 420779690819585, 1929849065177089,
  1961422577729537, 1022144771260417, 507245972422657, 581968068608001,
  101547119738881, 2154727647215617, 185552921952257, 1820791255597057,
  2099480006492161, 380648455929857, 1393933380747265, 1290397154279425,
  1828673728544769, 8824547180545, 647691403001857, 351912440365057,
  2239461580603393, 971429797429249, 1874900998422529, 64510408785921,
  1691578372456449, 1143589266522113, 1859971692101633, 690905619103745,
  1359096364138497, 424216604180481, 1364384005750785, 1730889000157185,
  313134388609025, 1489729270841345, 1971640841797633, 1964483681452033,
  2035639612604417, 1748372201406465, 1691969751351297, 581418312794113,
  2176875317166081, 1991450170490881, 233381677760513, 1912600476516353,
  600295902019585, 722046816354305, 358743183196161, 774176445038593,
  734109903093761, 581120349437953, 416244205355009, 1208981754216449,
  1752927685312513, 1221568692748289, 314144242794497, 1275622466781185,
  356221500522497, 28134720143361, 1781356610715649, 2186791188692993,
  549306050281473, 109206522822657, 1974063203352577, 1453262314143745,
  2086096888397825, 2142289421926401, 1003520853540865, 2134358227943425,
  855313880186881, 1059528166604801, 848094577033217, 1771639649861633,
  1770605770702849, 116233089318913, 535197619585025, 213305255788545,
  799857262460929, 246508037341185, 2236159287623681, 1640041851912193,
  2055173123866625, 472818454102017, 2140828193521665, 222170068287489,
  1757875487637505, 32446867308545, 1692382068211713, 1751161245794305,
  761391535357953, 481683266600961, 1079318436380673, 2223624828223489,
  912694643261441, 70173860036609, 1573291215028225, 1324069697880065,
  1397252853596161, 229688945410049, 803959493099521, 1509285867552769,
  54319659352065, 400370945753089, 22911100387329, 1234528219693057,
  930029131268097, 529099705548801, 2166323119390721, 1628926476550145,
  250651204386817, 1076089560498177, 1662763973738497, 486104398561281,
  230533577572353, 1753199744647169, 1773041554030593, 740589800783873,
  26694429704193, 977477111382017, 136023359094785, 2122246420168705,
  472769733066753, 518516906131457, 653257680617473, 328616537751553,
  1699395212935169, 669957452988417, 318198691921921, 1666567569932289,
  1459375260565505, 284114770984961, 781419504730113, 2237712320954369,
  1336899973152769, 679097143394305, 1114176390955009, 854646952296449,
  2168628979957761, 1565389414727681, 1812830131060737, 1]

/-- The cycle of `1` modulo `2^51`, every `2^10` steps: `2^10` checkpoints, the last one `1`. -/
def checkpoints51 : List ℕ := checkpoints51a ++ checkpoints51b ++ checkpoints51c ++ checkpoints51d

theorem checkpoints51_length : checkpoints51.length = 1024 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The first quarter of the certificate: `2^18` steps of `Φ` modulo `2^51`. -/
theorem chain51a :
    chain (2 ^ 51 - 1) (2 ^ 51 - 2 ^ 32) 1024 1 checkpoints51a = some 281474976710657 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The second quarter of the certificate: `2^18` steps of `Φ` modulo `2^51`. -/
theorem chain51b :
    chain (2 ^ 51 - 1) (2 ^ 51 - 2 ^ 32) 1024 281474976710657 checkpoints51b = some 1688849860263937 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The third quarter of the certificate: `2^18` steps of `Φ` modulo `2^51`. -/
theorem chain51c :
    chain (2 ^ 51 - 1) (2 ^ 51 - 2 ^ 32) 1024 1688849860263937 checkpoints51c = some 844424930131969 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The fourth quarter of the certificate: `2^18` steps of `Φ` modulo `2^51`. -/
theorem chain51d :
    chain (2 ^ 51 - 1) (2 ^ 51 - 2 ^ 32) 1024 844424930131969 checkpoints51d = some 1 := by
  decide +kernel

/-- **The certificate**: `2^20` steps of `Φ` modulo `2^51` from `1` come back to `1`, and every
value is `2^51 - 1` or below `2^51 - 2^32`. -/
theorem chain51 : chain (2 ^ 51 - 1) (2 ^ 51 - 2 ^ 32) 1024 1 checkpoints51 = some 1 :=
  chain_append _ _ _ _ _ (chain_append _ _ _ _ _ (chain_append _ _ _ _ _ chain51a chain51b) chain51c)
    chain51d

/-- Every row of the seed, modulo `2^51`, is `-1` or below `2^51 - 2^32`. -/
theorem cycle51 (t : ℕ) :
    orbit 1 t % 2 ^ 51 = 2 ^ 51 - 1 ∨ orbit 1 t % 2 ^ 51 < 2 ^ 51 - 2 ^ 32 := by
  obtain ⟨h1, h2⟩ := chain_sound (J := 51) (lo := 2 ^ 51 - 2 ^ 32) (S := 1024) (by norm_num)
    checkpoints51 1 1 chain51
  rw [checkpoints51_length] at h1 h2
  rw [orbit_mod_period h2 t]
  exact h1 _ (Nat.mod_lt _ (by norm_num))

/-- **Rowland's Conjecture 1 holds for central parts of at most 32 cells.** -/
theorem conjecture1_lt_two_pow_32 (x : ℕ) (hx : x < 2 ^ 32)
    (hper : ¬ ∃ p, 0 < p ∧ Function.Periodic (iota x) p) : IsRow x :=
  conjecture1_below 32 (fun w hw => ⟨51 - w - 1, runBound_of_cycle (by norm_num) cycle51 w hw⟩)
    x hx hper

end Rule30Equivalents.RowlandConjecture
