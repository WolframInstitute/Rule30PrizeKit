module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30NegabinaryTripling
public import Ruliology.CellularAutomata.Rule30UniversalLeftSide

/-!
# Sign of the base −2 correction in Rule 30, and eventual super-tripling

`Rule30NegabinaryTripling` reads the single-seed row at tick `t` from its right edge with weights
`(-2)^j` and shows that the row value `Signed.X t` and the `101`-triple correction `Signed.B t`
obey `Signed.X (t + 1) = 3 * Signed.X t - 2 * Signed.B t` at every tick (`Signed.tick`).

This module finds the sign of `Signed.B t` at every tick, and the eventual sign of the
corresponding correction for every finite nonzero initial row.

* `negabinary_bounds_all_t`: `4^t + 2 ≤ 3 * Signed.X t ≤ 4^(t + 1) - 1`, so `Signed.X t > 0`.
  This uses only that the left edge of the light cone, at depth `2 * t`, is black: any base `-2`
  reading of length `2 * t + 1` with top digit `1` lies in this range (`read_top_even_bounds`).
  The two bounds meet at `t = 0`; after that the seed never attains the lower one, since its
  right edge (depth 0) is always black.
* `left_prefix28_period4`: the first 28 left diagonals `Rule30Diagonals.D j t` (`j < 28`) satisfy
  `D j (t + 4) = D j t` for all `t ≥ 30`, and not from tick 29 (`D 27 29 ≠ D 27 33`). That these
  diagonals are eventually 4-periodic already follows from `Rule30UniversalLeftSide.seed_left_side`
  and `Rule30UniversalLeftSide.per28`; the new content is the exact onset 30.
* `negabinary_defect_ge30_domination`: for every `t ≥ 30`, the leftmost `101` triple of the settled
  prefix is centred on the even left diagonal `jMidOfPhase (t % 4)` (24, 2, 10, 2 by phase). Its
  depth `2 * t + 1 - j0` from the right edge is odd, so its weight is negative and outweighs every
  triple to its east: `3 * Signed.B t ≤ -(5 * 4^(t - jMidOfPhase (t % 4) / 2) + 1)`.
* `negabinary_defect_zero_iff`: `Signed.B t = 0 ↔ t ∈ {0, 1, 2, 4, 6, 8}`.
* `negabinary_defect_pos_iff`: `Signed.B 12 = 64`, `Signed.B 16 = 65536`, and
  `0 < Signed.B t ↔ t ∈ {12, 16}`.
* `negabinary_defect_neg_and_super_tripling_ge17`: for every `t ≥ 17`, `Signed.B t < 0`, hence
  `3 * Signed.X t < Signed.X (t + 1)`. Ticks below 30 are checked by evaluation.
* `finite_negabinary_tick_and_bounds`: for a configuration `x : Int → Bool` with leftmost black cell
  `lo` and white beyond `lo + S`, the readings `finiteX x lo S t` and `finiteB x lo S t` from
  `lo + S + t` westward obey `finiteX (t + 1) = 3 * finiteX t - 2 * finiteB t`, and `finiteX` has
  sign `(-1)^S` at every tick, with the generic range for a top digit at depth `S + 2 * t`.
* `finite_negabinary_eventual_super_tripling`: every such configuration eventually carries the
  28-wheel strip on its left side (`S28_universal`, a 28-wheel case of
  `Rule30UniversalLeftSide.universal_left_side`, proved here with
  `Rule30UniversalLeftSide.universal_of_strip`). From then on the leftmost `101` triple dominates
  `finiteB` with the sign opposite to `finiteX`, so `|finiteX (t + 1)| > 3 * |finiteX t|` forever:
  `3 * finiteX t < finiteX (t + 1)` for even `S` and `finiteX (t + 1) < 3 * finiteX t` for odd `S`.

`Rule30SignedDamage` studies the base `-2` difference of two rows agreeing past some depth; this
module studies the single row's own `Signed.X t` and `Signed.B t`. No bearing on Problems 1, 2 or 3
is claimed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NegabinarySignDomination

open Ruliology.CellularAutomata
open Rule30Jen Rule30Diagonals Rule30Realization Rule30FiniteDiagonals
open Rule30AgedLeftDiagonals Rule30UniversalLeftSide
open Rule30NegabinaryTripling

/-! ### Base `-2` magnitude and leading-term domination lemmas on `Signed.read` -/

theorem negTwo_pow_even (k : Nat) : ((-2 : Int) ^ (2 * k)) = ((4 ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Int.pow_succ, Int.pow_succ, ih, Nat.pow_succ]
    omega

theorem negTwo_pow_odd (k : Nat) : ((-2 : Int) ^ (2 * k + 1)) = -2 * ((4 ^ k : Nat) : Int) := by
  rw [Int.pow_succ, negTwo_pow_even]
  omega

/-- Exact range of any `2M`-digit base `-2` reading `Signed.read a (2 * M)`:
    `-2 * (4^M - 1) ≤ 3 * Signed.read a (2 * M) ≤ 4^M - 1`. -/
theorem read_even_range (a : Nat → Bool) (M : Nat) :
    -(2 * (((4 ^ M : Nat) : Int) - 1)) ≤ 3 * Signed.read a (2 * M) ∧
    3 * Signed.read a (2 * M) ≤ ((4 ^ M : Nat) : Int) - 1 := by
  induction M with
  | zero => simp [Signed.read]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega]
    simp only [Signed.read, negTwo_pow_odd, negTwo_pow_even, Nat.pow_succ]
    have h4 : (0 : Int) ≤ ((4 ^ M : Nat) : Int) := Int.natCast_nonneg _
    cases a (2 * M) <;> cases a (2 * M + 1) <;> simp only [Signed.bit, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Range of a reading whose top digit, at even depth `2 * M`, is `1` (sharp over all digit strings). -/
theorem read_top_even_bounds (a : Nat → Bool) (M : Nat) (htop : a (2 * M) = true) :
    ((4 ^ M : Nat) : Int) + 2 ≤ 3 * Signed.read a (2 * M + 1) ∧
    3 * Signed.read a (2 * M + 1) ≤ ((4 ^ (M + 1) : Nat) : Int) - 1 ∧
    0 < Signed.read a (2 * M + 1) := by
  have hr := read_even_range a M
  have h1 : (1 : Int) ≤ ((4 ^ M : Nat) : Int) := by
    have := Nat.one_le_pow M 4 (by omega)
    omega
  simp only [Signed.read, htop, Signed.bit, ↓reduceIte, negTwo_pow_even, Nat.pow_succ]
  omega

/-- Range of a reading whose top digit, at odd depth `2 * M + 1`, is `1` (sharp over all digit strings). -/
theorem read_top_odd_bounds (a : Nat → Bool) (M : Nat) (htop : a (2 * M + 1) = true) :
    -(8 * ((4 ^ M : Nat) : Int) - 2) ≤ 3 * Signed.read a (2 * M + 2) ∧
    3 * Signed.read a (2 * M + 2) ≤ -(2 * ((4 ^ M : Nat) : Int) + 1) ∧
    Signed.read a (2 * M + 2) < 0 := by
  have hr := read_even_range a M
  have h1 : (1 : Int) ≤ ((4 ^ M : Nat) : Int) := by
    have := Nat.one_le_pow M 4 (by omega)
    omega
  rw [show 2 * M + 2 = 2 * M + 1 + 1 by omega]
  simp only [Signed.read, htop, Signed.bit, ↓reduceIte, negTwo_pow_odd, negTwo_pow_even]
  cases a (2 * M) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Truncation lemma for `Signed.read`: zeros strictly between `m` and `n` do not change the sum. -/
theorem read_eq_of_zero_above (a : Nat → Bool) {m n : Nat} (hle : m ≤ n)
    (hz : ∀ d, m ≤ d → d < n → a d = false) :
    Signed.read a n = Signed.read a m := by
  induction n with
  | zero =>
    rw [show m = 0 by omega]
  | succ n ih =>
    by_cases hmn : m = n + 1
    · rw [hmn]
    · rw [Signed.read, hz n (by omega) (by omega), ih (by omega) (fun d h1 h2 => hz d h1 (by omega))]
      simp [Signed.bit]

/-- Geometric domination when the deepest nonzero bit is at odd depth `2 * M + 1` and depth `2 * M` is zero. -/
theorem read_dom_odd_gap (a : Nat → Bool) {N M : Nat} (hN : 2 * M + 2 ≤ N)
    (htop : a (2 * M + 1) = true) (hgap : a (2 * M) = false)
    (hz : ∀ d, 2 * M + 2 ≤ d → d < N → a d = false) :
    3 * Signed.read a N ≤ -(5 * ((4 ^ M : Nat) : Int) + 1) := by
  rw [read_eq_of_zero_above a hN hz]
  rw [show 2 * M + 2 = 2 * M + 1 + 1 by omega]
  simp only [Signed.read, htop, hgap, Signed.bit, Bool.false_eq_true, ↓reduceIte, negTwo_pow_odd, negTwo_pow_even]
  have hr := read_even_range a M
  omega

/-- Geometric domination when the deepest nonzero bit is at even depth `2 * M + 2` and depth `2 * M + 1` is zero. -/
theorem read_dom_even_gap (a : Nat → Bool) {N M : Nat} (hN : 2 * M + 3 ≤ N)
    (htop : a (2 * M + 2) = true) (hgap : a (2 * M + 1) = false)
    (hz : ∀ d, 2 * M + 3 ≤ d → d < N → a d = false) :
    10 * ((4 ^ M : Nat) : Int) + 2 ≤ 3 * Signed.read a N := by
  rw [read_eq_of_zero_above a hN hz]
  rw [show 2 * M + 3 = 2 * M + 1 + 1 + 1 by omega]
  have hpow : ((-2 : Int) ^ (2 * M + 1 + 1)) = 4 * ((4 ^ M : Nat) : Int) := by
    rw [show 2 * M + 1 + 1 = 2 * (M + 1) by omega, negTwo_pow_even, Nat.pow_succ]; omega
  simp only [Signed.read, htop, hgap, Signed.bit, Bool.false_eq_true, ↓reduceIte, hpow, negTwo_pow_even]
  have hr := read_even_range a M
  have h4 : (0 : Int) ≤ ((4 ^ M : Nat) : Int) := Int.natCast_nonneg _
  cases a (2 * M) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ### Left-edge bridge and the settled 28-wheel period-4 strip -/

theorem testBit_one_succ (k : Nat) : (1 : Nat).testBit (k + 1) = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : 1 < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have := Nat.one_le_pow k 2 (by omega)
    omega
  rw [Nat.div_eq_of_lt h1]
  rfl

theorem evol_ofRow_one : ∀ (t : Nat) (p : Int), evol (ofRow 1) t p = cell t p
  | 0, p => by
    simp only [evol, ofRow, cell]
    by_cases hp : p < 0
    · simp only [hp, ↓reduceIte]
      have hne : p ≠ 0 := by omega
      simp [hne]
    · simp only [hp, ↓reduceIte]
      by_cases h0 : p = 0
      · subst h0; rfl
      · have hpos : 1 ≤ p.toNat := by omega
        have hbit : (1 : Nat).testBit p.toNat = false := by
          obtain ⟨k, hk⟩ : ∃ k, p.toNat = k + 1 := ⟨p.toNat - 1, by omega⟩
          rw [hk]; exact testBit_one_succ k
        rw [hbit]; simp [h0]
  | t + 1, p => by
    show rule (evol (ofRow 1) t (p - 1)) (evol (ofRow 1) t p) (evol (ofRow 1) t (p + 1)) =
      rule (cell t (p - 1)) (cell t p) (cell t (p + 1))
    rw [evol_ofRow_one t (p - 1), evol_ofRow_one t p, evol_ofRow_one t (p + 1)]

theorem D_eq_rowAt {K : Nat} (hK : 1 < K) (t j : Nat) (hj : j < K) :
    D j t = (rowAt K 1 t).testBit j := by
  have h := Ld_ofRow hK 1 t j hj
  unfold Ld at h
  rw [evol_ofRow_one] at h
  have hp : (0 : Int) - (t : Int) + (j : Int) = (j : Int) - (t : Int) := by omega
  rw [hp] at h
  exact h

theorem rowAt_add (K v a : Nat) : ∀ b, rowAt K v (a + b) = rowAt K (rowAt K v a) b
  | 0 => rfl
  | b + 1 => by rw [← Nat.add_assoc, rowAt, rowAt, rowAt_add K v a b]

/-- Settled 28-wheel left prefix of the single seed at tick `32` (phase `0 mod 4`). -/
def L28_32 : Nat := 49407763

theorem rowAt28_1_32 : rowAt 28 1 32 = L28_32 := by decide +kernel

/-- The settled 28-wheel period-4 left strip, indexed so `t = 0` corresponds to single-seed tick `32`. -/
def S28 (j t : Nat) : Bool := (rowAt 28 L28_32 t).testBit j

theorem rowAt28_30_period4 : rowAt 28 (rowAt 28 1 30) 4 = rowAt 28 1 30 := by decide +kernel

theorem L28_32_period4 : rowAt 28 L28_32 4 = L28_32 := by decide +kernel

theorem S28_period4 (j t : Nat) : S28 j (t + 4) = S28 j t := by
  unfold S28
  rw [rowAt_add_period L28_32_period4]

theorem S28_mod4 (j t : Nat) : S28 j t = S28 j (t % 4) := by
  have hdiv : t = t % 4 + (t / 4) * 4 := by omega
  conv => lhs; rw [hdiv]
  unfold S28
  rw [rowAt_add_mul L28_32_period4]

/-- The first 28 left diagonals of the single seed repeat with period 4 from tick `30`, and not
    from tick `29` (`D 27 29 ≠ D 27 33`). Eventual period 4 also follows from
    `Rule30UniversalLeftSide.seed_left_side` and `Rule30UniversalLeftSide.per28`. -/
theorem left_prefix28_period4 :
    (∀ t, 30 ≤ t → ∀ j, j < 28 → D j (t + 4) = D j t) ∧ D 27 29 ≠ D 27 33 := by
  constructor
  · intro t ht j hj
    rw [D_eq_rowAt (K := 28) (by omega) (t + 4) j hj, D_eq_rowAt (K := 28) (by omega) t j hj]
    obtain ⟨k, rfl⟩ : ∃ k, t = 30 + k := ⟨t - 30, by omega⟩
    rw [show 30 + k + 4 = 30 + (k + 4) by omega,
        rowAt_add 28 1 30 (k + 4), rowAt_add 28 1 30 k,
        rowAt_add_period rowAt28_30_period4]
  · rw [D_eq_rowAt (K := 28) (by omega) 29 27 (by omega),
        D_eq_rowAt (K := 28) (by omega) 33 27 (by omega)]
    decide

theorem D_ge30_eq_S28 (t j : Nat) (ht : 30 ≤ t) (hj : j < 28) :
    D j t = S28 j (t % 4) := by
  have h30 : ∀ k, rowAt 28 1 (30 + k) = rowAt 28 1 (30 + k % 4) := by
    intro k
    have hdiv : k = k % 4 + (k / 4) * 4 := by omega
    conv => lhs; rw [hdiv, rowAt_add 28 1 30 (k % 4 + k / 4 * 4),
      rowAt_add_mul rowAt28_30_period4, ← rowAt_add]
  have hphase : ∀ r, r < 4 → rowAt 28 1 (30 + r) = rowAt 28 L28_32 ((30 + r) % 4) := by
    intro r hr
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  rw [D_eq_rowAt (K := 28) (by omega) t j hj]
  obtain ⟨k, rfl⟩ : ∃ k, t = 30 + k := ⟨t - 30, by omega⟩
  rw [h30 k, hphase (k % 4) (by omega)]
  have hmod : (30 + k % 4) % 4 = (30 + k) % 4 := by omega
  rw [hmod]; rfl

/-- Moving-left center `j0` of the leftmost `101` triple in the settled 28-wheel strip `S28`
    at phase `r = t % 4`: `(24, 2, 10, 2)`. -/
def jMidOfPhase : Nat → Nat
  | 0 => 24
  | 1 => 2
  | 2 => 10
  | _ => 2

theorem jMidOfPhase_props (r : Nat) :
    jMidOfPhase r % 2 = 0 ∧ 2 ≤ jMidOfPhase r ∧ jMidOfPhase r ≤ 24 := by
  cases r with
  | zero => decide
  | succ r =>
    cases r with
    | zero => decide
    | succ r =>
      cases r with
      | zero => decide
      | succ _ => simp [jMidOfPhase]

theorem s28_leftmost_101_check :
    ([0, 1, 2, 3] : List Nat).all (fun r =>
      let j0 := jMidOfPhase r
      (S28 (j0 - 1) r && !S28 j0 r && S28 (j0 + 1) r) &&
      (List.range j0).all fun j =>
        if 1 ≤ j then !(S28 (j - 1) r && !S28 j r && S28 (j + 1) r) else true) = true := by
  decide +kernel

theorem s28_leftmost_101 (r : Nat) (hr : r < 4) :
    let j0 := jMidOfPhase r
    S28 (j0 - 1) r = true ∧ S28 j0 r = false ∧ S28 (j0 + 1) r = true ∧
    (∀ j, 1 ≤ j → j < j0 → !(S28 (j - 1) r && !S28 j r && S28 (j + 1) r) = true) := by
  have hmem : r ∈ ([0, 1, 2, 3] : List Nat) := by
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hall := List.all_eq_true.mp s28_leftmost_101_check r hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
  rcases hall with ⟨⟨⟨h1, h2⟩, h3⟩, hbef⟩
  refine ⟨h1, h2, h3, ?_⟩
  intro j hj1 hj2
  have h := List.all_eq_true.mp hbef j (List.mem_range.mpr hj2)
  simpa [hj1] using h

/-! ### Finite nonzero configurations: base `-2` reading, bounds, and universal super-tripling -/

/-- Base `-2` row reading for any configuration `x` supported in `[lo, lo + S]`, read from `lo + S + t` westward. -/
def finiteX (x : Int → Bool) (lo : Int) (S t : Nat) : Int :=
  Signed.read (fun j => Rd x (lo + S) j t) (S + 2 * t + 1)

/-- Base `-2` `101`-triple correction for `x` supported in `[lo, lo + S]`. -/
def finiteB (x : Int → Bool) (lo : Int) (S t : Nat) : Int :=
  Signed.read (Signed.mark (fun j => Rd x (lo + S) j t)) (S + 2 * t + 1)

theorem evol_eq_false_left {x : Int → Bool} {lo : Int} (hleft : ∀ p, p < lo → x p = false) :
    ∀ (t : Nat) (p : Int), p < lo - t → evol x t p = false
  | 0, p, hp => hleft p (by omega)
  | t + 1, p, hp => by
    show rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = false
    rw [evol_eq_false_left hleft t (p - 1) (by omega),
        evol_eq_false_left hleft t p (by omega),
        evol_eq_false_left hleft t (p + 1) (by omega)]
    rfl

theorem evol_eq_false_right {x : Int → Bool} {hi : Int} (hright : ∀ p, hi < p → x p = false) :
    ∀ (t : Nat) (p : Int), hi + t < p → evol x t p = false
  | 0, p, hp => hright p (by omega)
  | t + 1, p, hp => by
    show rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = false
    rw [evol_eq_false_right hright t (p - 1) (by omega),
        evol_eq_false_right hright t p (by omega),
        evol_eq_false_right hright t (p + 1) (by omega)]
    rfl

theorem evol_left_edge_true {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hleft : ∀ p, p < lo → x p = false) :
    ∀ t : Nat, evol x t (lo - t) = true := by
  intro t
  have hrec := Ld_recurrence hleft
  have h0 : Ld x lo 0 0 = true := by simpa [Ld, evol] using hlo
  have ht := rec_zero hrec h0 t
  simpa [Ld] using ht

theorem finiteRow_next {x : Int → Bool} {lo : Int} {S : Nat}
    (hright : ∀ p, lo + S < p → x p = false) (t : Nat) :
    (fun j => Rd x (lo + S) j (t + 1)) = Signed.child (fun j => Rd x (lo + S) j t) := by
  funext j
  match j with
  | 0 =>
    simp only [Rd, Signed.child, Signed.prev]
    have e := evol_succ' x t (lo + S + (t + 1 : Nat) - (0 : Nat))
      (lo + S + t - (0 : Nat)) (lo + S + t + 1) (lo + S + t + 2) (by omega) (by omega) (by omega)
    rw [e, evol_eq_false_right hright t (lo + S + t + 1) (by omega),
        evol_eq_false_right hright t (lo + S + t + 2) (by omega)]
  | 1 =>
    simp only [Rd, Signed.child, Signed.prev]
    have e := evol_succ' x t (lo + S + (t + 1 : Nat) - (1 : Nat))
      (lo + S + t - (1 : Nat)) (lo + S + t - (0 : Nat)) (lo + S + t + 1) (by omega) (by omega) (by omega)
    rw [e, evol_eq_false_right hright t (lo + S + t + 1) (by omega)]
  | j + 2 =>
    simp only [Rd, Signed.child, Signed.prev]
    exact evol_succ' x t (lo + S + (t + 1 : Nat) - (j + 2 : Nat))
      (lo + S + t - (j + 2 : Nat)) (lo + S + t - (j + 1 : Nat)) (lo + S + t - (j : Nat))
      (by omega) (by omega) (by omega)

/-- The base `-2` tick identity for every finite nonzero configuration `x` with leftmost black cell
    `lo` and white beyond `lo + S`, and the range and sign `(-1)^S` of `finiteX` at every tick, which
    come from the black left edge at depth `S + 2 * t`. -/
theorem finite_negabinary_tick_and_bounds (x : Int → Bool) (lo : Int) (S : Nat)
    (hlo : x lo = true) (hleft : ∀ p, p < lo → x p = false)
    (hright : ∀ p, lo + S < p → x p = false) :
    (∀ t, finiteX x lo S (t + 1) = 3 * finiteX x lo S t - 2 * finiteB x lo S t) ∧
    (S % 2 = 0 → ∀ t,
      ((4 ^ (S / 2 + t) : Nat) : Int) + 2 ≤ 3 * finiteX x lo S t ∧
      3 * finiteX x lo S t ≤ ((4 ^ (S / 2 + t + 1) : Nat) : Int) - 1 ∧
      0 < finiteX x lo S t) ∧
    (S % 2 = 1 → ∀ t,
      -(8 * ((4 ^ (S / 2 + t) : Nat) : Int) - 2) ≤ 3 * finiteX x lo S t ∧
      3 * finiteX x lo S t ≤ -(2 * ((4 ^ (S / 2 + t) : Nat) : Int) + 1) ∧
      finiteX x lo S t < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold finiteX finiteB
    have hz : ∀ i, S + 2 * t + 1 ≤ i → Rd x (lo + S) i t = false := by
      intro i hi
      unfold Rd
      exact evol_eq_false_left hleft t _ (by omega)
    have hzm : ∀ i, S + 2 * t + 1 ≤ i → Signed.mark (fun j => Rd x (lo + S) j t) i = false := by
      intro i hi
      simp [Signed.mark, Signed.hole, hz i hi]
    rw [finiteRow_next hright t, show S + 2 * (t + 1) + 1 = (S + 2 * t + 1) + 2 by omega,
        Signed.finite_tick (fun j => Rd x (lo + S) j t) (S + 2 * t + 1) (hz _ (by omega)) (hz _ (by omega)),
        Signed.pad _ _ _ (by omega) hz, Signed.pad _ _ _ (by omega) hzm]
  · intro heven t
    unfold finiteX
    have hlen : S + 2 * t + 1 = 2 * (S / 2 + t) + 1 := by omega
    rw [hlen]
    apply read_top_even_bounds
    unfold Rd
    have hp : lo + (S : Int) + (t : Int) - ((2 * (S / 2 + t) : Nat) : Int) = lo - (t : Int) := by omega
    rw [hp]
    exact evol_left_edge_true hlo hleft t
  · intro hodd t
    unfold finiteX
    have hlen : S + 2 * t + 1 = 2 * (S / 2 + t) + 2 := by omega
    rw [hlen]
    apply read_top_odd_bounds
    unfold Rd
    have hp : lo + (S : Int) + (t : Int) - ((2 * (S / 2 + t) + 1 : Nat) : Int) = lo - (t : Int) := by omega
    rw [hp]
    exact evol_left_edge_true hlo hleft t

/-! ### Single-seed specialization and complete sign classification -/

theorem finiteX_seed (t : Nat) : finiteX (ofRow 1) 0 0 t = Signed.X t := by
  unfold finiteX Signed.X Signed.row
  rw [show 0 + 2 * t + 1 = 2 * t + 1 by omega]
  have hfun : (fun j => Rd (ofRow 1) (0 + (0 : Nat)) j t) = fun j => R j t := by
    funext j
    unfold Rd R
    rw [evol_ofRow_one]
    have hp : (0 : Int) + ((0 : Nat) : Int) + (t : Int) - (j : Int) = (t : Int) - (j : Int) := by omega
    rw [hp]
  rw [hfun]

theorem finiteB_seed (t : Nat) : finiteB (ofRow 1) 0 0 t = Signed.B t := by
  unfold finiteB Signed.B Signed.row
  rw [show 0 + 2 * t + 1 = 2 * t + 1 by omega]
  have hfun : (fun j => Rd (ofRow 1) (0 + (0 : Nat)) j t) = fun j => R j t := by
    funext j
    unfold Rd R
    rw [evol_ofRow_one]
    have hp : (0 : Int) + ((0 : Nat) : Int) + (t : Int) - (j : Int) = (t : Int) - (j : Int) := by omega
    rw [hp]
  rw [hfun]

theorem ofRow_one_right : ∀ p : Int, (0 : Int) + (0 : Nat) < p → ofRow 1 p = false := by
  intro p hp
  unfold ofRow
  have hnotlt : ¬ p < 0 := by omega
  simp only [hnotlt, ↓reduceIte]
  obtain ⟨k, hk⟩ : ∃ k, p.toNat = k + 1 := ⟨p.toNat - 1, by omega⟩
  rw [hk]; exact testBit_one_succ k

/-- `4^t + 2 ≤ 3 * Signed.X t ≤ 4^(t + 1) - 1` and `0 < Signed.X t` for every `t`, from the black
    left edge at depth `2 * t` alone. -/
theorem negabinary_bounds_all_t (t : Nat) :
    ((4 ^ t : Nat) : Int) + 2 ≤ 3 * Signed.X t ∧
    3 * Signed.X t ≤ ((4 ^ (t + 1) : Nat) : Int) - 1 ∧
    0 < Signed.X t := by
  have h := (finite_negabinary_tick_and_bounds (ofRow 1) 0 0 (by decide) (ofRow_left 1) ofRow_one_right).2.1 rfl t
  simpa [finiteX_seed] using h

/-- Core geometric domination step: whenever the first 28 left diagonals of `x` match `S28 · r` at tick `t`
    (with `S / 2 + t ≥ 13`), the leftmost `101` triple at `jMidOfPhase r` dominates `finiteB x lo S t`. -/
theorem finiteB_dom_of_S28 {x : Int → Bool} {lo : Int} {S t r : Nat}
    (hr : r < 4) (hM : 14 ≤ S / 2 + t)
    (hmatch : ∀ j, j < 28 → Ld x lo j t = S28 j r) :
    (S % 2 = 0 →
      3 * finiteB x lo S t ≤ -(5 * ((4 ^ (S / 2 + t - jMidOfPhase r / 2) : Nat) : Int) + 1)) ∧
    (S % 2 = 1 →
      10 * ((4 ^ (S / 2 + t - jMidOfPhase r / 2) : Nat) : Int) + 2 ≤ 3 * finiteB x lo S t) := by
  let j0 := jMidOfPhase r
  have hj0p := jMidOfPhase_props r
  have hspec := s28_leftmost_101 r hr
  dsimp only at hspec
  rcases hspec with ⟨hb_m1, hb_0, hb_p1, hbef⟩
  let a : Nat → Bool := fun d => Rd x (lo + S) d t
  have ha_eq : ∀ j, j < 28 → a (S + 2 * t - j) = S28 j r := by
    intro j hj
    have h1 : a (S + 2 * t - j) = Ld x lo j t := by
      unfold a Rd Ld
      apply evol_congr
      omega
    rw [h1, hmatch j hj]
  have hmark_at : ∀ d, 2 ≤ d → d ≤ S + 2 * t →
      S + 2 * t + 1 - d < 27 →
      Signed.mark a d =
        (S28 (S + 2 * t - d) r && !S28 (S + 2 * t + 1 - d) r && S28 (S + 2 * t + 2 - d) r) := by
    intro d hd2 hdle hlt
    obtain ⟨d2, rfl⟩ : ∃ d2, d = d2 + 2 := ⟨d - 2, by omega⟩
    simp only [Signed.mark, Signed.hole, Signed.prev]
    have h0 : a (d2 + 2) = S28 (S + 2 * t - (d2 + 2)) r := by
      have e0 : d2 + 2 = S + 2 * t - (S + 2 * t - (d2 + 2)) := by omega
      conv => lhs; rw [e0]
      exact ha_eq _ (by omega)
    have h1 : a (d2 + 1) = S28 (S + 2 * t + 1 - (d2 + 2)) r := by
      have e1 : d2 + 1 = S + 2 * t - (S + 2 * t + 1 - (d2 + 2)) := by omega
      conv => lhs; rw [e1]
      exact ha_eq _ (by omega)
    have h2 : a d2 = S28 (S + 2 * t + 2 - (d2 + 2)) r := by
      have e2 : d2 = S + 2 * t - (S + 2 * t + 2 - (d2 + 2)) := by omega
      conv => lhs; rw [e2]
      exact ha_eq _ (by omega)
    rw [h0, h1, h2]
  have htop_mark : Signed.mark a (S + 2 * t + 1 - j0) = true := by
    rw [hmark_at _ (by omega) (by omega) (by omega)]
    have e0 : S + 2 * t - (S + 2 * t + 1 - j0) = j0 - 1 := by omega
    have e1 : S + 2 * t + 1 - (S + 2 * t + 1 - j0) = j0 := by omega
    have e2 : S + 2 * t + 2 - (S + 2 * t + 1 - j0) = j0 + 1 := by omega
    rw [e0, e1, e2, hb_m1, hb_0, hb_p1]; rfl
  have hgap_mark : Signed.mark a (S + 2 * t - j0) = false := by
    rw [hmark_at _ (by omega) (by omega) (by omega)]
    have e1 : S + 2 * t + 1 - (S + 2 * t - j0) = j0 + 1 := by omega
    rw [e1, hb_p1]; simp
  have habove_zero : ∀ d, S + 2 * t + 2 - j0 ≤ d → d < S + 2 * t + 1 → Signed.mark a d = false := by
    intro d hd1 hd2
    rw [hmark_at d (by omega) (by omega) (by omega)]
    let j := S + 2 * t + 1 - d
    have hj1 : 1 ≤ j := by omega
    have hj2 : j < j0 := by omega
    have hnot := hbef j hj1 hj2
    have e0 : S + 2 * t - d = j - 1 := by omega
    have e1 : S + 2 * t + 1 - d = j := by omega
    have e2 : S + 2 * t + 2 - d = j + 1 := by omega
    rw [e0, e1, e2]
    cases h : (S28 (j - 1) r && !S28 j r && S28 (j + 1) r) <;> simp_all
  constructor
  · intro heven
    unfold finiteB
    let M := S / 2 + t - j0 / 2
    have hd_eq : 2 * M + 1 = S + 2 * t + 1 - j0 := by omega
    have hgap_eq : 2 * M = S + 2 * t - j0 := by omega
    have habove_eq : 2 * M + 2 = S + 2 * t + 2 - j0 := by omega
    exact read_dom_odd_gap (Signed.mark a) (N := S + 2 * t + 1) (M := M) (by omega)
      (hd_eq ▸ htop_mark) (hgap_eq ▸ hgap_mark)
      (fun d h1 h2 => habove_zero d (by omega) h2)
  · intro hodd
    unfold finiteB
    let M := S / 2 + t - j0 / 2
    have hd_eq : 2 * M + 2 = S + 2 * t + 1 - j0 := by omega
    have hgap_eq : 2 * M + 1 = S + 2 * t - j0 := by omega
    have habove_eq : 2 * M + 3 = S + 2 * t + 2 - j0 := by omega
    exact read_dom_even_gap (Signed.mark a) (N := S + 2 * t + 1) (M := M) (by omega)
      (hd_eq ▸ htop_mark) (hgap_eq ▸ hgap_mark)
      (fun d h1 h2 => habove_zero d (by omega) h2)

/-- For `t ≥ 30` the leftmost `101` triple of the single seed dominates `Signed.B t`, which is negative. -/
theorem negabinary_defect_ge30_domination (t : Nat) (ht : 30 ≤ t) :
    3 * Signed.B t ≤ -(5 * ((4 ^ (t - jMidOfPhase (t % 4) / 2) : Nat) : Int) + 1) := by
  have h := (finiteB_dom_of_S28 (x := ofRow 1) (lo := 0) (S := 0) (t := t) (r := t % 4)
    (by omega) (by omega) (by
      intro j hj
      have hld : Ld (ofRow 1) 0 j t = D j t := by
        unfold Ld D; rw [evol_ofRow_one]; apply cell_congr; omega
      rw [hld]
      exact D_ge30_eq_S28 t j ht hj)).1 rfl
  simpa [finiteB_seed] using h

/-- Pure-`Nat` `101`-triple test at right-edge depth `d` on `r = rowAt (2*t+2) 1 t`. -/
def seedHole (r t d : Nat) : Bool :=
  2 ≤ d && d ≤ 2 * t &&
    r.testBit (2 * t - d) && !r.testBit (2 * t + 1 - d) && r.testBit (2 * t + 2 - d)

/-- Pure-`Nat` accumulator splitting `Signed.B t` into positive (even-depth) and negative (odd-depth) sums. -/
def seedBPosNegGo (r t : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, pos, neg => (pos, neg)
  | d + 1, pos, neg =>
    if seedHole r t d then
      if d % 2 == 0 then seedBPosNegGo r t d (pos + (1 <<< d)) neg
      else seedBPosNegGo r t d pos (neg + (1 <<< d))
    else seedBPosNegGo r t d pos neg

/-- Pure-`Nat` `(pos, neg)` decomposition of `Signed.B t` (`Signed.B t = pos - neg`). -/
def seedBPosNeg (t : Nat) : Nat × Nat :=
  seedBPosNegGo (rowAt (2 * t + 2) 1 t) t (2 * t + 1) 0 0

theorem seedBPosNegGo_eq (r t : Nat) :
    ∀ n pos neg,
      ((seedBPosNegGo r t n pos neg).1 : Int) - ((seedBPosNegGo r t n pos neg).2 : Int) =
      (pos : Int) - (neg : Int) + Signed.read (seedHole r t) n
  | 0, pos, neg => by simp [seedBPosNegGo, Signed.read]
  | d + 1, pos, neg => by
    unfold seedBPosNegGo
    have ih := seedBPosNegGo_eq r t d
    have hshift : (1 <<< d : Nat) = 2 ^ d := by simp [Nat.shiftLeft_eq]
    by_cases hh : seedHole r t d = true
    · simp only [hh, ↓reduceIte]
      by_cases he : d % 2 = 0
      · have hbeq : (d % 2 == 0) = true := by simp [he]
        simp only [hbeq, ↓reduceIte]
        rw [ih, Signed.read, hh]
        have hpow : ((-2 : Int) ^ d) = ((2 ^ d : Nat) : Int) := by
          obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
          rw [negTwo_pow_even]
          have : (2 : Nat) ^ (2 * k) = 4 ^ k := by rw [Nat.pow_mul]
          rw [this]
        simp only [Signed.bit, ↓reduceIte, hshift, hpow]
        omega
      · have hbeq : (d % 2 == 0) = false := by simp [he]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [ih, Signed.read, hh]
        have hpow : ((-2 : Int) ^ d) = -((2 ^ d : Nat) : Int) := by
          obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
          rw [negTwo_pow_odd]
          have : (2 : Nat) ^ (2 * k + 1) = 2 * 4 ^ k := by
            rw [Nat.pow_succ, Nat.pow_mul]; change 4 ^ k * 2 = 2 * 4 ^ k; omega
          rw [this]; omega
        simp only [Signed.bit, ↓reduceIte, hshift, hpow]
        omega
    · have hf : seedHole r t d = false := Bool.eq_false_iff.mpr hh
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [ih, Signed.read, hf]
      simp [Signed.bit]

theorem signedB_eq_posNeg (t : Nat) :
    Signed.B t = ((seedBPosNeg t).1 : Int) - ((seedBPosNeg t).2 : Int) := by
  unfold seedBPosNeg
  rw [seedBPosNegGo_eq]
  simp only [Int.ofNat_zero, Int.sub_self, Int.zero_add]
  unfold Signed.B Signed.row
  have hfun : ∀ d, d < 2 * t + 1 →
      Signed.mark (fun j => R j t) d = seedHole (rowAt (2 * t + 2) 1 t) t d := by
    intro d hd
    have hbit : ∀ j, j ≤ 2 * t → R j t = (rowAt (2 * t + 2) 1 t).testBit (2 * t - j) := by
      intro j hj
      have hRD : R j t = D (2 * t - j) t := by
        unfold R D; apply cell_congr; omega
      rw [hRD, D_eq_rowAt (K := 2 * t + 2) (by omega) t (2 * t - j) (by omega)]
    unfold Signed.mark Signed.hole seedHole
    cases d with
    | zero => simp [Signed.prev]
    | succ d =>
      cases d with
      | zero => simp [Signed.prev]
      | succ d =>
        simp only [Signed.prev, show 2 ≤ d + 2 by omega, show d + 2 ≤ 2 * t by omega,
                   decide_true, Bool.true_and]
        rw [hbit (d + 2) (by omega), hbit (d + 1) (by omega), hbit d (by omega)]
        have e1 : 2 * t - (d + 1) = 2 * t + 1 - (d + 2) := by omega
        have e2 : 2 * t - d = 2 * t + 2 - (d + 2) := by omega
        rw [e1, e2]
  have hread : ∀ n, n ≤ 2 * t + 1 →
      Signed.read (Signed.mark fun j => R j t) n =
      Signed.read (seedHole (rowAt (2 * t + 2) 1 t) t) n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Signed.read]
      rw [ih (by omega), hfun n (by omega)]
  exact hread (2 * t + 1) (Nat.le_refl _)

theorem small_t_seedB_check :
    ((seedBPosNeg 0).1 == (seedBPosNeg 0).2) = true ∧
    ((seedBPosNeg 1).1 == (seedBPosNeg 1).2) = true ∧
    ((seedBPosNeg 2).1 == (seedBPosNeg 2).2) = true ∧
    ((seedBPosNeg 4).1 == (seedBPosNeg 4).2) = true ∧
    ((seedBPosNeg 6).1 == (seedBPosNeg 6).2) = true ∧
    ((seedBPosNeg 8).1 == (seedBPosNeg 8).2) = true ∧
    ((seedBPosNeg 12).1 == (seedBPosNeg 12).2 + 64) = true ∧
    ((seedBPosNeg 16).1 == (seedBPosNeg 16).2 + 65536) = true ∧
    ([3, 5, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] : List Nat).all
      (fun t => decide ((seedBPosNeg t).1 < (seedBPosNeg t).2)) = true := by
  decide +kernel

theorem signedB_zero_of_eq {t : Nat} (h : ((seedBPosNeg t).1 == (seedBPosNeg t).2) = true) :
    Signed.B t = 0 := by
  rw [signedB_eq_posNeg]
  have heq : (seedBPosNeg t).1 = (seedBPosNeg t).2 := beq_iff_eq.mp h
  omega

theorem signedB_neg_of_mem_list {t : Nat}
    (ht : t ∈ ([3, 5, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] : List Nat)) :
    Signed.B t < 0 := by
  rw [signedB_eq_posNeg]
  have hlt : (seedBPosNeg t).1 < (seedBPosNeg t).2 :=
    of_decide_eq_true (List.all_eq_true.mp small_t_seedB_check.2.2.2.2.2.2.2.2 t ht)
  omega

theorem signedB_neg_ge17 (t : Nat) (ht : 17 ≤ t) : Signed.B t < 0 := by
  by_cases h30 : 30 ≤ t
  · have hb := negabinary_defect_ge30_domination t h30
    have hp : (0 : Int) ≤ ((4 ^ (t - jMidOfPhase (t % 4) / 2) : Nat) : Int) := Int.natCast_nonneg _
    omega
  · apply signedB_neg_of_mem_list
    have hcases : t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨
                  t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The ticks of pure tripling: `Signed.B t = 0 ↔ t ∈ {0, 1, 2, 4, 6, 8}`. -/
theorem negabinary_defect_zero_iff (t : Nat) :
    Signed.B t = 0 ↔ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8 := by
  have hsm := small_t_seedB_check
  have h12 : Signed.B 12 = 64 := by
    rw [signedB_eq_posNeg]; have := beq_iff_eq.mp hsm.2.2.2.2.2.2.1; omega
  have h16 : Signed.B 16 = 65536 := by
    rw [signedB_eq_posNeg]; have := beq_iff_eq.mp hsm.2.2.2.2.2.2.2.1; omega
  constructor
  · intro h0
    by_cases h17 : 17 ≤ t
    · have := signedB_neg_ge17 t h17; omega
    · have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨
                    t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have := signedB_neg_of_mem_list (t := 3) (by decide); omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have := signedB_neg_of_mem_list (t := 5) (by decide); omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have := signedB_neg_of_mem_list (t := 7) (by decide); omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · have := signedB_neg_of_mem_list (t := 9) (by decide); omega
      · have := signedB_neg_of_mem_list (t := 10) (by decide); omega
      · have := signedB_neg_of_mem_list (t := 11) (by decide); omega
      · omega
      · have := signedB_neg_of_mem_list (t := 13) (by decide); omega
      · have := signedB_neg_of_mem_list (t := 14) (by decide); omega
      · have := signedB_neg_of_mem_list (t := 15) (by decide); omega
      · omega
  · intro hcases
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact signedB_zero_of_eq hsm.1
    · exact signedB_zero_of_eq hsm.2.1
    · exact signedB_zero_of_eq hsm.2.2.1
    · exact signedB_zero_of_eq hsm.2.2.2.1
    · exact signedB_zero_of_eq hsm.2.2.2.2.1
    · exact signedB_zero_of_eq hsm.2.2.2.2.2.1

/-- The ticks below tripling: `Signed.B 12 = 64`, `Signed.B 16 = 65536`, and
    `0 < Signed.B t ↔ t ∈ {12, 16}`. -/
theorem negabinary_defect_pos_iff :
    Signed.B 12 = 64 ∧ Signed.B 16 = 65536 ∧ (∀ t : Nat, 0 < Signed.B t ↔ t = 12 ∨ t = 16) := by
  have hsm := small_t_seedB_check
  have h12 : Signed.B 12 = 64 := by
    rw [signedB_eq_posNeg]; have := beq_iff_eq.mp hsm.2.2.2.2.2.2.1; omega
  have h16 : Signed.B 16 = 65536 := by
    rw [signedB_eq_posNeg]; have := beq_iff_eq.mp hsm.2.2.2.2.2.2.2.1; omega
  refine ⟨h12, h16, ?_⟩
  intro t
  constructor
  · intro hpos
    by_cases h17 : 17 ≤ t
    · have := signedB_neg_ge17 t h17; omega
    · have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨
                    t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have := signedB_zero_of_eq hsm.1; omega
      · have := signedB_zero_of_eq hsm.2.1; omega
      · have := signedB_zero_of_eq hsm.2.2.1; omega
      · have := signedB_neg_of_mem_list (t := 3) (by decide); omega
      · have := signedB_zero_of_eq hsm.2.2.2.1; omega
      · have := signedB_neg_of_mem_list (t := 5) (by decide); omega
      · have := signedB_zero_of_eq hsm.2.2.2.2.1; omega
      · have := signedB_neg_of_mem_list (t := 7) (by decide); omega
      · have := signedB_zero_of_eq hsm.2.2.2.2.2.1; omega
      · have := signedB_neg_of_mem_list (t := 9) (by decide); omega
      · have := signedB_neg_of_mem_list (t := 10) (by decide); omega
      · have := signedB_neg_of_mem_list (t := 11) (by decide); omega
      · exact Or.inl rfl
      · have := signedB_neg_of_mem_list (t := 13) (by decide); omega
      · have := signedB_neg_of_mem_list (t := 14) (by decide); omega
      · have := signedB_neg_of_mem_list (t := 15) (by decide); omega
      · exact Or.inr rfl
  · intro hcases
    rcases hcases with rfl | rfl <;> omega

/-- `Signed.B t < 0` and `3 * Signed.X t < Signed.X (t + 1)` for every `t ≥ 17` on the single seed. -/
theorem negabinary_defect_neg_and_super_tripling_ge17 (t : Nat) (ht : 17 ≤ t) :
    Signed.B t < 0 ∧ 3 * Signed.X t < Signed.X (t + 1) := by
  have hneg := signedB_neg_ge17 t ht
  have htick := Signed.tick t
  exact ⟨hneg, by omega⟩

/-! ### Universality of `S28` and eventual super-tripling for every finite nonzero configuration -/

theorem s28_step_check :
    ([0, 1, 2, 3] : List Nat).all (fun r => S28 0 r && S28 1 r) = true ∧
    ([0, 1, 2, 3] : List Nat).all (fun r =>
      ([0, 1, 2] : List Nat).all (fun j => S28 j ((r + 1) % 4) == S28 j r) &&
      (S28 3 ((r + 1) % 4) == !S28 3 r)) = true ∧
    ([0, 1, 2, 3] : List Nat).all (fun r =>
      (List.range 8).all (fun j => S28 j ((r + 2) % 4) == S28 j r) &&
      (S28 8 ((r + 2) % 4) == !S28 8 r)) = true ∧
    (List.range 27).all (fun m =>
      if m == 2 || m == 7 then true
      else ([0, 1, 2, 3] : List Nat).any (fun r => S28 m r)) = true := by
  decide +kernel

theorem S28_universal {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hleft : ∀ p, p < lo → x p = false) :
    ∃ s0 T : Nat, ∀ t, T ≤ t → ∀ j, j < 28 → Ld x lo j (t + s0) = S28 j t := by
  have hrec := Ld_recurrence hleft
  have ha0 : Ld x lo 0 0 = true := by simpa [Ld, evol] using hlo
  have h01 : (∀ t, S28 0 t = true) ∧ (∀ t, S28 1 t = true) := by
    have hall := s28_step_check.1
    constructor <;> (
      intro t
      rw [S28_mod4]
      have hmem : t % 4 ∈ ([0, 1, 2, 3] : List Nat) := by
        have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
      have h := List.all_eq_true.mp hall (t % 4) hmem
      simp only [Bool.and_eq_true] at h
      first | exact h.1 | exact h.2)
  have hC : ∀ j t, j + 2 ≤ 27 → S28 (j + 2) (t + 1) = xor (S28 j t) (S28 (j + 1) t || S28 (j + 2) t) := by
    intro j t hj
    unfold S28
    simp only [rowAt]
    exact stepK_bit_step (by omega) _
  have hstep : ∀ m, m + 1 ≤ 27 →
      (∀ T, ∃ t, T ≤ t ∧ S28 m t = true) ∨
      ∃ L, (∀ j, j ≤ m → ∀ t, S28 j (t + L) = S28 j t) ∧ ∀ t, S28 (m + 1) (t + L) = !S28 (m + 1) t := by
    intro m hm
    by_cases hm2 : m = 2
    · subst hm2
      right
      refine ⟨1, ?_, ?_⟩
      · intro j hj t
        rw [S28_mod4 j (t + 1), S28_mod4 j t, show (t + 1) % 4 = (t % 4 + 1) % 4 by omega]
        have hmemr : t % 4 ∈ ([0, 1, 2, 3] : List Nat) := by
          have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
        have hmemj : j ∈ ([0, 1, 2] : List Nat) := by
          have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp s28_step_check.2.1 (t % 4) hmemr)
        exact beq_iff_eq.mp (List.all_eq_true.mp h.1 j hmemj)
      · intro t
        rw [S28_mod4 3 (t + 1), S28_mod4 3 t, show (t + 1) % 4 = (t % 4 + 1) % 4 by omega]
        have hmemr : t % 4 ∈ ([0, 1, 2, 3] : List Nat) := by
          have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
        have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp s28_step_check.2.1 (t % 4) hmemr)
        exact beq_iff_eq.mp h.2
    · by_cases hm7 : m = 7
      · subst hm7
        right
        refine ⟨2, ?_, ?_⟩
        · intro j hj t
          rw [S28_mod4 j (t + 2), S28_mod4 j t, show (t + 2) % 4 = (t % 4 + 2) % 4 by omega]
          have hmemr : t % 4 ∈ ([0, 1, 2, 3] : List Nat) := by
            have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
            rcases this with h | h | h | h <;> simp [h]
          have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp s28_step_check.2.2.1 (t % 4) hmemr)
          exact beq_iff_eq.mp (List.all_eq_true.mp h.1 j (List.mem_range.mpr (by omega)))
        · intro t
          rw [S28_mod4 8 (t + 2), S28_mod4 8 t, show (t + 2) % 4 = (t % 4 + 2) % 4 by omega]
          have hmemr : t % 4 ∈ ([0, 1, 2, 3] : List Nat) := by
            have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
            rcases this with h | h | h | h <;> simp [h]
          have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp s28_step_check.2.2.1 (t % 4) hmemr)
          exact beq_iff_eq.mp h.2
      · left
        have hcheck := List.all_eq_true.mp s28_step_check.2.2.2 m (List.mem_range.mpr (by omega))
        have hcond : (m == 2 || m == 7) = false := by
          have h1 : (m == 2) = false := beq_false_of_ne hm2
          have h2 : (m == 7) = false := beq_false_of_ne hm7
          simp [h1, h2]
        rw [hcond] at hcheck
        simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
        obtain ⟨r, hr_mem, hr_true⟩ := List.any_eq_true.mp hcheck
        have hr4 : r < 4 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl | rfl | rfl <;> omega
        intro T
        refine ⟨4 * T + r, by omega, ?_⟩
        rw [S28_mod4, show (4 * T + r) % 4 = r by omega]
        exact hr_true
  obtain ⟨s0, hs0⟩ := universal_of_strip (J := 27) (by omega) hrec ha0 h01.1 h01.2 hC hstep
  have hUnif : ∀ n, n ≤ 28 → ∃ T, ∀ j, j < n → ∀ t, T ≤ t → Ld x lo j (t + s0) = S28 j t := by
    intro n
    induction n with
    | zero => intro _; exact ⟨0, fun j hj => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨T1, hT1⟩ := ih (by omega)
      obtain ⟨T2, hT2⟩ := hs0 n (by omega)
      refine ⟨max T1 T2, fun j hj t ht => ?_⟩
      by_cases hjn : j < n
      · exact hT1 j hjn t (by omega)
      · have e : j = n := by omega
        subst e
        exact hT2 t (by omega)
  obtain ⟨T, hT⟩ := hUnif 28 (Nat.le_refl _)
  exact ⟨s0, T, fun t ht j hj => hT j hj t ht⟩

/-- For every finite nonzero configuration `x` with leftmost black cell `lo` and white beyond
    `lo + S`, the leftmost `101` triple eventually dominates `finiteB` with the sign opposite to
    `finiteX`, so `|finiteX (t + 1)| > 3 * |finiteX t|` from some tick on. -/
theorem finite_negabinary_eventual_super_tripling (x : Int → Bool) (lo : Int) (S : Nat)
    (hlo : x lo = true) (hleft : ∀ p, p < lo → x p = false)
    (hright : ∀ p, lo + S < p → x p = false) :
    ∃ T s : Nat, ∀ t, T ≤ t →
      (S % 2 = 0 →
        3 * finiteB x lo S t ≤ -(5 * ((4 ^ (S / 2 + t - jMidOfPhase ((t + s) % 4) / 2) : Nat) : Int) + 1) ∧
        finiteB x lo S t < 0 ∧
        3 * finiteX x lo S t < finiteX x lo S (t + 1)) ∧
      (S % 2 = 1 →
        10 * ((4 ^ (S / 2 + t - jMidOfPhase ((t + s) % 4) / 2) : Nat) : Int) + 2 ≤ 3 * finiteB x lo S t ∧
        0 < finiteB x lo S t ∧
        finiteX x lo S (t + 1) < 3 * finiteX x lo S t) := by
  obtain ⟨s0, T0, hU⟩ := S28_universal hlo hleft
  have htick := (finite_negabinary_tick_and_bounds x lo S hlo hleft hright).1
  let s := 4 - s0 % 4
  refine ⟨max (T0 + s0) 14, s, ?_⟩
  intro t ht
  have hmatch : ∀ j, j < 28 → Ld x lo j t = S28 j ((t + s) % 4) := by
    intro j hj
    have hu := hU (t - s0) (by omega) j hj
    rw [show t - s0 + s0 = t by omega, S28_mod4] at hu
    have hmod : (t - s0) % 4 = (t + s) % 4 := by
      dsimp only [s]
      omega
    rw [hmod] at hu
    exact hu
  have hdom := finiteB_dom_of_S28 (x := x) (lo := lo) (S := S) (t := t) (r := (t + s) % 4)
    (by omega) (by omega) hmatch
  have h4 : (0 : Int) ≤ ((4 ^ (S / 2 + t - jMidOfPhase ((t + s) % 4) / 2) : Nat) : Int) :=
    Int.natCast_nonneg _
  have htk := htick t
  constructor
  · intro heven
    have hb := hdom.1 heven
    exact ⟨hb, by omega, by omega⟩
  · intro hodd
    have hb := hdom.2 hodd
    exact ⟨hb, by omega, by omega⟩

end Ruliology.CellularAutomata.Rule30NegabinarySignDomination
