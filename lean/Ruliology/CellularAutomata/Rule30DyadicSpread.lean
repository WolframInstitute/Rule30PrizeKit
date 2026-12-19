module

public import Ruliology.CellularAutomata.Rule30WhiteDegree
public import Ruliology.CellularAutomata.Rule30FiniteStateTime

/-!
# Dyadic spread, white tests and finite-state time

For a compatible address, measure the distance of each residue to zero
on its dyadic clock. Outside the ordinary signed integers the normalized
distance reaches 1/3 arbitrarily late. Excluding in turn the multipliers
3, 5, 17, 257 and so on raises the thresholds to 2/5, 7/17, 106/257,
27031/65537 and beyond. The thresholds are repeating Thue–Morse prefixes.

A descent between just two precisions proves the whole chain. At the
same high precisions the circular span of two white-padding targets gives
a test degree bound and the stencil rank gives a machine size bound.
The machine statement has no white-padding assumption.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DyadicSpread

open Rule30FiniteStateTime
open Rule30AutomatonGroupFractal (genOfPair)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Distance from the zero residue at precision k. -/
def distance (s : Address) (k : Nat) : Nat :=
  min (s.val k) (2^k - s.val k)

/-- Multiplication of an address by a natural number. -/
def scale (q : Nat) (s : Address) : Address where
  val k := (s.val k * q) % 2^k
  lt k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  compat i j h := by
    change (s.val j * q) % 2^j % 2^i = (s.val i * q) % 2^i
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h), ← s.compat i j h,
        Nat.mul_mod (s.val j % 2^i) q, Nat.mod_mod, ← Nat.mul_mod]

private theorem address_eq (s t : Address) (h : s.val = t.val) : s = t := by
  cases s with
  | mk a ha ca =>
    cases t with
    | mk b hb cb =>
      change a = b at h
      subst b
      rfl

private theorem scale_one (s : Address) : scale 1 s = s := by
  apply address_eq
  funext k
  change (s.val k * 1) % 2^k = s.val k
  rw [Nat.mul_one, Nat.mod_eq_of_lt (s.lt k)]

/-- At precision k the unsigned integer t represents either sign of s. -/
private def Represents (s : Address) (k t : Nat) : Prop :=
  s.val k = t % 2^k ∨ (s.val k + t) % 2^k = 0

private theorem represents_distance (s : Address) (k : Nat) :
    Represents s k (distance s k) := by
  unfold distance
  have h := s.lt k
  by_cases a : s.val k ≤ 2^k - s.val k
  · rw [Nat.min_eq_left a]
    exact .inl (Nat.mod_eq_of_lt h).symm
  · rw [Nat.min_eq_right (by omega)]
    exact .inr (by rw [Nat.add_sub_of_le (by omega), Nat.mod_self])

private theorem Represents.down {s : Address} {i j t : Nat} (h : Represents s j t)
    (ij : i ≤ j) : Represents s i t := by
  have d := Nat.pow_dvd_pow 2 ij
  rcases h with pos | neg
  · left
    rw [← s.compat i j ij, pos, Nat.mod_mod_of_dvd _ d]
  · right
    rw [← s.compat i j ij, Nat.mod_add_mod, ← Nat.mod_mod_of_dvd (s.val j+t) d,
        neg, Nat.zero_mod]

private theorem Represents.of_remainder {s : Address} {k t r : Nat}
    (h : Represents s k t) (e : t % 2^k = r % 2^k) : Represents s k r := by
  rcases h with pos | neg
  · exact .inl (pos.trans e)
  · right
    rw [← Nat.add_mod_mod, ← e, Nat.add_mod_mod]
    exact neg

private theorem Represents.times {s : Address} {k t : Nat} (h : Represents s k t)
    (q : Nat) : Represents (scale q s) k (q*t) := by
  rcases h with pos | neg
  · left
    change (s.val k * q) % 2^k = (q*t) % 2^k
    rw [pos, Nat.mul_mod (t % 2^k) q, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm t q]
  · right
    change ((s.val k * q) % 2^k + q*t) % 2^k = 0
    rw [Nat.mod_add_mod, Nat.mul_comm q t, ← Nat.add_mul,
        Nat.mul_mod, neg, Nat.zero_mul, Nat.zero_mod]

private theorem Represents.fold {s : Address} {k t : Nat} (h : Represents s k t)
    (ht : t < 2^k) : distance s k = t ∨ distance s k + t = 2^k := by
  have lt := s.lt k
  unfold distance
  rcases h with pos | neg
  · rw [Nat.mod_eq_of_lt ht] at pos
    omega
  · by_cases lo : s.val k + t < 2^k
    · rw [Nat.mod_eq_of_lt lo] at neg
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at neg
      omega

private theorem Represents.bound {s : Address} {k t : Nat} (h : Represents s k t) :
    distance s k ≤ t := by
  have lt := s.lt k
  by_cases small : t < 2^k
  · have f := h.fold small
    unfold distance at f ⊢
    omega
  · unfold distance
    omega

private theorem nondecreasing (s : Address) {i j : Nat} (ij : i ≤ j) :
    distance s i ≤ distance s j :=
  ((represents_distance s j).down ij).bound

/-- A bounded nonnegative excess at arbitrarily late hits forces an
ordinary signed multiple. -/
private theorem bounded_excess {s : Address} {A q C : Nat}
    (often : ∀ m, ∃ k, m ≤ k ∧ A * 2^k ≤ q * distance s k)
    (cap : ∀ k, q * distance s k ≤ A * 2^k + C) :
    Ordinary (scale q s) := by
  have small : ∀ i, distance (scale q s) i ≤ C := by
    intro i
    obtain ⟨k,ik,hit⟩ := often i
    let r := q * distance s k - A * 2^k
    have e : q * distance s k = r + A * 2^k := by unfold r; omega
    have eq : (q * distance s k) % 2^k = r % 2^k := by
      rw [e, Nat.add_mul_mod_self_right]
    have h := ((represents_distance s k).times q).of_remainder eq
    have b : r ≤ C := by have := cap k; unfold r; omega
    exact Nat.le_trans (nondecreasing _ ik) (Nat.le_trans h.bound b)
  obtain ⟨t,_,ht⟩ := Rule30FiniteStateTime.bounded (scale q s) C small
  exact ⟨t,ht⟩

/-- A jump of L digits. The sum of the two small endpoint distances
prevents wraparound to the other sign in the last residue interval. -/
private theorem descend {s : Address} {L R i : Nat}
    (a : (2^L+1)*distance s i < (R+1)*2^i)
    (b : (2^L+1)*distance s (i+L) < (R+1)*2^(i+L)) :
    distance s (i+L) ≤ R*2^i + distance s i := by
  have sum : distance s (i+L) + distance s i < (R+1)*2^i := by
    have e : 2^(i+L) + 2^i = (2^L+1)*2^i := by
      rw [Nat.pow_add, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2^i)]
    have both : (2^L+1)*distance s (i+L) + (2^L+1)*distance s i <
        (R+1)*2^(i+L) + (R+1)*2^i := by omega
    rw [← Nat.mul_add, ← Nat.mul_add, e, Nat.mul_left_comm (R+1)] at both
    exact Nat.lt_of_mul_lt_mul_left both
  rw [Nat.add_mul, Nat.one_mul] at sum
  by_cases lo : distance s (i+L) < R*2^i
  · omega
  let z := distance s (i+L) - R*2^i
  have eq : distance s (i+L) % 2^i = z % 2^i := by
    have h : distance s (i+L) = z + R*2^i := by unfold z; omega
    rw [h, Nat.add_mul_mod_self_right]
  have r := ((represents_distance s (i+L)).down (show i ≤ i+L by omega)).of_remainder eq
  have h := r.fold (by unfold z; omega)
  unfold z at h
  omega

private theorem carry {A q L R i : Nat} (id : q*R + A = A*2^L) :
    q*(R*2^i) + A*2^i = A*2^(i+L) := by
  rw [← Nat.mul_assoc, ← Nat.add_mul, id, Nat.mul_assoc, ← Nat.pow_add,
      Nat.add_comm L i]

/-- Passing from A/q to (R+1)/(2^L+1) costs just the exceptional
multiplier q, provided qR+A=A·2^L. -/
private theorem raise_level {s : Address} {A q L R : Nat} (hl : 0 < L)
    (id : q*R + A = A*2^L)
    (often : ∀ m, ∃ k, m ≤ k ∧ A*2^k ≤ q*distance s k)
    (outside : ¬ Ordinary (scale q s)) (m : Nat) :
    ∃ k, m ≤ k ∧ (R+1)*2^k ≤ (2^L+1)*distance s k := by
  apply Classical.byContradiction
  intro no
  have low (j : Nat) (mj : m ≤ j) :
      (2^L+1)*distance s j < (R+1)*2^j :=
    Nat.lt_of_not_ge (fun ge => no ⟨j,mj,ge⟩)
  apply outside
  apply bounded_excess (C := q * 2^(m+L)) often
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases small : j < m+L
    · have h : distance s j ≤ 2^(m+L) := by
        have v := Nat.pow_le_pow_right (show 0 < 2 by decide)
          (show j ≤ m+L by omega)
        have := s.lt j
        unfold distance
        omega
      have := Nat.mul_le_mul_left q h
      omega
    let i := j-L
    have mi : m ≤ i := by unfold i; omega
    have ji : i+L = j := by unfold i; omega
    have prev := ih i (by omega)
    have step := Nat.mul_le_mul_left q (descend (low i mi) (low (i+L) (by omega)))
    rw [Nat.mul_add] at step
    have e := carry (i := i) id
    rw [← ji]
    omega

/-! ## The increasing chain of thresholds -/

/-- The half-length of the repeating binary block is 2^n. -/
def base (n : Nat) := 2^(2^n)

/-- The successive exceptional multipliers are 3, 5, 17, 257, … . -/
def denom (n : Nat) := base n + 1

/-- Numerator of the threshold at level n, starting at 1/3. -/
def numer : Nat → Nat
  | 0 => 1
  | n+1 => (base n - 1)*numer n + 1

/-- Exclude ordinary signed time and the first n exceptional multipliers. -/
def Outside (s : Address) (n : Nat) : Prop :=
  ¬ Ordinary s ∧ ∀ j < n, ¬ Ordinary (scale (denom j) s)

private theorem next_base (n : Nat) : base (n+1) = base n * base n := by
  unfold base
  rw [Nat.pow_succ 2 n, Nat.mul_two, Nat.pow_add]

private theorem identity_step (n : Nat) :
    denom n * ((base n - 1)*numer n) + numer n = numer n * 2^(2^(n+1)) := by
  have pos : 0 < base n := Nat.pow_pos (by decide)
  have e : (base n+1)*(base n-1)+1 = base n*base n := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one]
    have big : base n ≤ base n * base n := by
      have h := Nat.mul_le_mul_left (base n) (show 1 ≤ base n by omega)
      rwa [Nat.mul_one] at h
    omega
  change (base n+1) * ((base n-1)*numer n) + numer n = numer n * base (n+1)
  rw [next_base, ← Nat.mul_assoc, Nat.mul_comm (numer n) (base n * base n)]
  have h := congrArg (fun t => t * numer n) e
  simpa only [Nat.add_mul, Nat.one_mul] using h

/-- Every level of the dyadic spread chain. The first five thresholds
are 1/3, 2/5, 7/17, 106/257 and 27031/65537. Each lower bound holds
at arbitrarily large precisions, for a single compatible address. -/
theorem address_spread (s : Address) (n : Nat) (h : Outside s n) :
    ∀ m, ∃ k, m ≤ k ∧ numer n * 2^k ≤ denom n * distance s k := by
  induction n with
  | zero =>
    have ord : ¬ Ordinary (scale 1 s) := by rw [scale_one]; exact h.1
    have zero : ∀ m, ∃ k, m ≤ k ∧ 0 * 2^k ≤ 1 * distance s k := by
      intro m; exact ⟨m, Nat.le_refl _, by simp⟩
    exact raise_level (A := 0) (q := 1) (L := 1) (R := 0) (by decide) (by decide) zero ord
  | succ n ih =>
    have prev : Outside s n := ⟨h.1,fun j hj => h.2 j (by omega)⟩
    exact raise_level (A := numer n) (q := denom n)
      (L := 2^(n+1)) (R := (base n-1)*numer n)
      (Nat.pow_pos (by decide)) (identity_step n) (ih prev) (h.2 n (by omega))

/-! ## The two transfers -/

open Rule30WhiteDegree (Target Feasible signed circular_span target_zero)

/-- Turn the one-step compatibility supplied by a white-padding address
into compatibility at every smaller precision. -/
def fromWhite {B : Nat} {a : Nat → Nat} (h : Rule30WhiteDegree.Address B a) :
    Address where
  val := a
  lt i := (h.1 i).1
  compat i j := by
    change i ≤ j → a j % 2^i = a i
    induction j with
    | zero =>
      intro hi
      have e : i = 0 := by omega
      subst i
      exact Nat.mod_eq_of_lt (h.1 0).1
    | succ j ih =>
      intro hi
      by_cases last : i = j+1
      · subst i
        exact Nat.mod_eq_of_lt (h.1 (j+1)).1
      have le : i ≤ j := by omega
      rcases h.2 j with same | lift
      · rw [same, ih le]
      · rw [lift, Nat.add_mod, ih le, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 le),
          Nat.add_zero, Nat.mod_eq_of_lt (h.1 i).1]

/-- At modulus twice the width, the distance from zero adds directly
to the degree floor, up to the fixed white-padding allowance B. -/
theorem degree_at {s : Address} {B k d : Nat} (hb : 0 < B)
    (target : Target B (k+1) (s.val (k+1))) (test : Feasible (2^k) d) :
    2^k + distance s (k+1) ≤ d+B := by
  have lt := s.lt (k+1)
  unfold distance
  by_cases low : d+B < 2*2^k
  · have uv := circular_span hb rfl test low target (target_zero hb (k+1))
    have vu := circular_span hb rfl test low (target_zero hb (k+1)) target
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    simp only [signed, ite_eq_left pos] at uv vu
    by_cases small : s.val (k+1) < 2^k
    · rw [ite_eq_left small] at uv
      rw [Nat.pow_succ] at lt ⊢
      omega
    · rw [ite_eq_right small] at vu
      rw [Nat.pow_succ] at lt ⊢
      omega
  · rw [Nat.pow_succ] at lt ⊢
    omega

/-- A common sequence of high precisions for every applicable test and
machine. The arithmetic hypothesis does not mention either application. -/
theorem high_widths (s : Address) (n : Nat) (h : Outside s n) (m : Nat) :
    ∃ k, m ≤ k ∧ numer n * 2^(k+1) ≤ denom n * distance s (k+1) := by
  obtain ⟨j,hj,hit⟩ := address_spread s n h (m+1)
  cases j with
  | zero => omega
  | succ k => exact ⟨k,by omega,hit⟩

/-- A single address with white padding at every precision forces
arbitrarily large dyadic test costs. No machine is assumed. -/
theorem degree_spread {s : Address} {B n : Nat} (hb : 0 < B)
    (targets : ∀ j, Target B j (s.val j)) (h : Outside s n) (m : Nat) :
    ∃ k, m ≤ k ∧ ∀ d, Feasible (2^k) d →
      (denom n + 2*numer n)*2^k ≤ denom n*(d+B) := by
  obtain ⟨k,mk,hit⟩ := high_widths s n h m
  refine ⟨k,mk,?_⟩
  intro d test
  have bound := Nat.mul_le_mul_left (denom n) (degree_at (s := s) hb (targets (k+1)) test)
  rw [Nat.mul_add] at bound
  rw [Nat.add_mul, Nat.mul_assoc 2 (numer n), Nat.mul_comm 2 (numer n * 2^k),
      Nat.mul_assoc (numer n), ← Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add_left hit _) bound

/-- The state bound applies to any signed-action limit with this address.
Both the machine and the cylinder can be chosen after the precision. -/
theorem states_at {s : Address} {f : List Bool → Bool} {k n : Nat}
    (app : Approximates f s) (hit : numer n * 2^(k+1) ≤ denom n * distance s (k+1))
    (M : Machine) (p : List Bool)
    (ok : ∀ j, j+1 < 2^(k+1) → ∀ u, Sample j u → M.bit u = f (p ++ u)) :
    numer n * 2^(k+1) ≤ denom n * M.states.length := by
  exact Nat.le_trans hit (Nat.mul_le_mul_left _ (limit_state_bound app M p (k+1) ok))

/-- The Rule 30 time action requires linearly many states on arbitrarily
large dyadic stencil tests. No white-padding hypothesis is needed. -/
theorem state_spread (s : Address) (n : Nat) (h : Outside s n) (m : Nat) :
    ∃ k, m ≤ k ∧ ∀ (M : Machine) (p : List Bool),
      (∀ j, j+1 < 2^(k+1) → ∀ u, Sample j u →
        M.bit u = timeFlag [genOfPair false false] s (p ++ u)) →
      numer n * 2^(k+1) ≤ denom n * M.states.length := by
  obtain ⟨k,mk,hit⟩ := high_widths s n h m
  exact ⟨k,mk,states_at (power_approximates [genOfPair false false] rfl s) hit⟩

end Ruliology.CellularAutomata.Rule30DyadicSpread
