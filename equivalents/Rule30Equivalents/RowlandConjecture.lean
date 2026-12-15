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
  `depth_dichotomy`) is a row of the single cell. This question remains open.
* `conjecture1_iff_runs`: Conjecture 1 iff for every `w` the black runs that start just left of a
  white cell at `w` (bit `w + 1` upward) have bounded length in the rows. By compactness, unbounded
  runs at `w` converge to a negative integer of `K` whose highest white cell is `w`.
* `conjecture1_below`: the finite form. Bounded runs at every `w < Q` give Conjecture 1 for every
  central part of at most `Q` cells.
* `runBound_of_cycle`: if every point of the seed cycle modulo `2^J` is `2^J - 1` or below
  `2^J - 2^Q`, then a white bit at `w < Q ≤ J` is followed by a white bit at some `w < j < J`.
  This supplies the run bounds needed by `conjecture1_below`.

These statements concern the right edge. No relation between Conjecture 1 and Problem 1 is known.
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

/-! ### A sufficient condition on the seed cycle -/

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

end Rule30Equivalents.RowlandConjecture
