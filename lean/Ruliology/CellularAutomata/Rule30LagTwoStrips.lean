module

public import Ruliology.CellularAutomata.Rule30WesternCut
public import Ruliology.CellularAutomata.Rule30SourceObservables

@[expose] public section

/-!
# Lag-two products cut at western doublings

Write black as `+1` and white as `-1`. Follow the left inputs of two cells backwards, one tick and
one site west at a time. A tick of Rule 30 copies the left input, reversed where the OR of the other
two inputs is black. So the product of the two cells reverses at a step exactly when one of the two OR
gates fires (`pair_step`). Along whole rays the product is the product where they land plus twice a
signed count in `{-1, 0, 1}` (`pair_ray`), the two-ray form of
`Rule30AntitheticGreenAndTauberian.spin_ray`.

Take the cells `(t, c)` and `(t + d + 1, c + 1 - d)`, whose moving indices differ by two; `d = 1` is
lag two in time. Cut their rays where `Rule30WesternCut` cuts one ray: at a doubling, wheel `j` settled
to white and wheel `j + 1` complemented every `p` ticks. `charge` is the count on the wheels after the
cut.

* `boundary_reading`: the landing product is `-1` on one parity of `t`. On the other it is `-1 + 2 b`,
  where `b` says whether wheel `j + 1` differs from itself `d` ticks later.
* `shift_count`: over `p` ticks such differences number `d` modulo two.
* `block_sum`: so in every column, over every late `2 * p` ticks, the product minus twice the charge
  sums to `2 * b - 2 * p`, the same `b` each time, with `b` and `d` of the same parity. The one-cell
  rests of `Rule30WesternCut.doubling_window` sum to at most `p + 1` over any window; these have the
  mean `-1 + b / p`.
* `strip_parity`, `strip_drift`: the strip between cuts at clocks `p` and `q` sums to a fixed parity
  over every common multiple of the clocks. If `p` divides `q` it sums to the same integer over every
  late `2 * q` ticks, which is odd when `d` is odd and `q / p` even.
* `strips_exist`: every row with a leftmost black cell has such cuts at every clock `p` and every even
  multiple of it, in every column, by `Rule30WesternCut.exists_clock`.

The product of the two observed cells cancels from a strip. A strip compares what the western wheels
leave at two cuts. Nothing here bounds the lag-two correlation of a column.
-/

namespace Ruliology.CellularAutomata.Rule30LagTwoStrips

open Rule30Realization Rule30FiniteDiagonals Rule30WesternCut
open Rule30AntitheticGreenAndTauberian (spinValP2)
open Rule30P2Bridge (sumTo sumTo_succ sumTo_add sumTo_congr)
open Rule30SourceObservables (bit)

/-! ## Two rays -/

/-- The product of the cells at `(t, c)` and `(u, d)`. -/
def spinPair (x : Int → Bool) (t u : Nat) (c d : Int) : Int :=
  spinValP2 (evol x t c) * spinValP2 (evol x u d)

/-- Minus the product of the two left inputs where exactly one of the two OR gates fires, else `0`. -/
def pairDefect (x : Int → Bool) (t u : Nat) (c d : Int) : Int :=
  if xor (evol x t c || evol x t (c + 1)) (evol x u d || evol x u (d + 1)) then
    -spinPair x t u (c - 1) (d - 1)
  else 0

private theorem local_pair (l₀ l₁ m₀ m₁ : Bool) :
    spinValP2 (xor l₀ m₀) * spinValP2 (xor l₁ m₁) - spinValP2 l₀ * spinValP2 l₁ =
      2 * (if xor m₀ m₁ then -(spinValP2 l₀ * spinValP2 l₁) else 0) := by
  cases l₀ <;> cases l₁ <;> cases m₀ <;> cases m₁ <;> decide

/-- One step back along both rays. -/
theorem pair_step (x : Int → Bool) (t u : Nat) (c d : Int) :
    spinPair x (t + 1) (u + 1) c d = spinPair x t u (c - 1) (d - 1) + 2 * pairDefect x t u c d := by
  have h := local_pair (evol x t (c - 1)) (evol x u (d - 1)) (evol x t c || evol x t (c + 1))
    (evol x u d || evol x u (d + 1))
  change spinPair x (t + 1) (u + 1) c d - spinPair x t u (c - 1) (d - 1) =
    2 * pairDefect x t u c d at h
  omega

/-- The defects of the first `m` steps back along the two rays. -/
def pairRayDefect (x : Int → Bool) : Nat → Nat → Int → Int → Nat → Int
  | _, _, _, _, 0 => 0
  | t, u, c, d, m + 1 =>
    pairDefect x (t - 1) (u - 1) c d + pairRayDefect x (t - 1) (u - 1) (c - 1) (d - 1) m

/-- `m` steps back along both rays. -/
theorem pair_ray (x : Int → Bool) (m t u : Nat) (c d : Int) (ht : m ≤ t) (hu : m ≤ u) :
    spinPair x t u c d =
      spinPair x (t - m) (u - m) (c - m) (d - m) + 2 * pairRayDefect x t u c d m := by
  induction m generalizing t u c d with
  | zero => simp [pairRayDefect]
  | succ m ih =>
    obtain ⟨t', rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    obtain ⟨u', rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
    rw [pair_step, pairRayDefect]
    simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
    have next := ih t' u' (c - 1) (d - 1) (by omega) (by omega)
    rw [show c - ((m + 1 : Nat) : Int) = c - 1 - m by omega,
      show d - ((m + 1 : Nat) : Int) = d - 1 - m by omega]
    omega

/-! ## Differences along a wheel -/

/-- `1` where `w` differs from itself `d` ticks later, `0` where it does not. -/
def shiftBit (w : Nat → Bool) (d u : Nat) : Int := bit (xor (w u) (w (u + d)))

private theorem count_xor (a b : Nat → Bool) (n : Nat) :
    sumTo (fun i => bit (xor (a i) (b i))) n % 2 =
      (sumTo (fun i => bit (a i)) n + sumTo (fun i => bit (b i)) n) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo_succ]
    have step : bit (xor (a n) (b n)) % 2 = (bit (a n) + bit (b n)) % 2 := by
      cases a n <;> cases b n <;> decide
    rw [show sumTo (fun i => bit (a i)) n + bit (a n) +
      (sumTo (fun i => bit (b i)) n + bit (b n)) =
      (sumTo (fun i => bit (a i)) n + sumTo (fun i => bit (b i)) n) +
        (bit (a n) + bit (b n)) by omega, Int.add_emod, ih, step, ← Int.add_emod]

/-- Parity can be read along either side of a `p` by `d` rectangle. -/
private theorem swap_shift (w : Nat → Bool) (u p d : Nat) :
    sumTo (fun i => shiftBit w d (u + i)) p % 2 = sumTo (fun i => shiftBit w p (u + i)) d % 2 := by
  unfold shiftBit
  rw [count_xor (fun i => w (u + i)) (fun i => w (u + i + d)),
    count_xor (fun i => w (u + i)) (fun i => w (u + i + p))]
  let f := fun i => bit (w (u + i))
  have bridge (a b : Nat) :
      sumTo f (a + b) = sumTo f a + sumTo (fun i => bit (w (u + i + a))) b := by
    rw [sumTo_add]
    congr 1
    apply sumTo_congr
    intro i _
    simp only [f]
    congr 2
    omega
  have left := bridge p d
  have right := bridge d p
  rw [Nat.add_comm d p] at right
  change (sumTo f p + sumTo (fun i => bit (w (u + i + d))) p) % 2 =
    (sumTo f d + sumTo (fun i => bit (w (u + i + p))) d) % 2
  omega

/-- If `w` is complemented every `p` ticks, then over any `p` late ticks the places where `w` differs
from itself `d` ticks later number `d` modulo two. -/
theorem shift_count {w : Nat → Bool} {s p u : Nat} (anti : ∀ t, s ≤ t → w (t + p) = !w t)
    (hu : s ≤ u) (d : Nat) : sumTo (fun i => shiftBit w d (u + i)) p % 2 = (d : Int) % 2 := by
  rw [swap_shift, sumTo_congr _ (fun _ => 1) _ (fun i _ => ?_)]
  · induction d with
    | zero => rfl
    | succ d ih => rw [sumTo_succ, Int.add_emod, ih, ← Int.add_emod]; rfl
  · unfold shiftBit
    rw [anti _ (by omega)]
    cases w (u + i) <;> decide

theorem shift_period {w : Nat → Bool} {s p : Nat} (anti : ∀ t, s ≤ t → w (t + p) = !w t)
    (d u : Nat) (hu : s ≤ u) : shiftBit w d (u + p) = shiftBit w d u := by
  unfold shiftBit
  rw [anti u hu, show u + p + d = u + d + p by omega, anti _ (by omega)]
  cases w u <;> cases w (u + d) <;> decide

/-! ## The cut -/

/-- The tick at which the first ray, from tick `t` of column `c`, meets wheel `j` or `j + 1`. -/
def landingTime (e : Int) (j : Nat) (c : Int) (t : Nat) : Nat := t - steps (c - e) j t

/-- `0` where the first ray lands on wheel `j`. Where it lands on wheel `j + 1`, whether that wheel
differs from itself `d` ticks later. -/
def landingBit (x : Int → Bool) (e : Int) (j : Nat) (c : Int) (d t : Nat) : Int :=
  if ((t : Int) + (c - e) - j) % 2 = 0 then 0
  else shiftBit (Ld x e (j + 1)) d (landingTime e j c t)

/-- The count on the wheels after `j` for the cells `(t, c)` and `(t + d + 1, c + 1 - d)`. -/
def charge (x : Int → Bool) (e : Int) (j : Nat) (c : Int) (d t : Nat) : Int :=
  pairRayDefect x t (t + d + 1) c (c + 1 - d) (steps (c - e) j t)

private theorem steps_le {e c : Int} {j t : Nat} (h : j + (c - e).natAbs ≤ t) :
    2 * (steps (c - e) j t : Int) ≤ t + (c - e) - j ∧
      (t : Int) + (c - e) - j < 2 * steps (c - e) j t + 2 := by
  unfold steps; omega

/-- After a doubling, the landing product is `-1`, or `-1 + 2` where wheel `j + 1` differs from itself
`d` ticks later. -/
theorem boundary_reading {x : Int → Bool} {e c : Int} {j s p t : Nat} (d : Nat)
    (h : Doubles x e j s p) (ht : j + 2 * (s + p + 1) + (c - e).natAbs ≤ t) :
    spinPair x t (t + d + 1) c (c + 1 - d) =
      -1 + 2 * landingBit x e j c d t + 2 * charge x e j c d t := by
  obtain ⟨black, turn⟩ := after_doubling h
  have two := steps_le (e := e) (c := c) (j := j) (t := t) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = steps (c - e) j t := ⟨_, rfl⟩
  rw [← hm] at two
  have step := pair_ray x m t (t + d + 1) c (c + 1 - d) (by omega) (by omega)
  have site (i u : Nat) (r : Int) (hr : r = e - u + i) : evol x u r = Ld x e i u := by
    subst hr; rfl
  unfold charge landingBit landingTime
  rw [← hm]
  by_cases phase : ((t : Int) + (c - e) - j) % 2 = 0
  · rw [ite_eq_left phase]
    have land : spinPair x (t - m) (t + d + 1 - m) (c - m) (c + 1 - d - m) = -1 := by
      unfold spinPair
      rw [site j (t - m) (c - m) (by omega), site (j + 2) (t + d + 1 - m) (c + 1 - d - m) (by omega),
        h.1 _ (by omega), black _ (by omega)]
      decide
    rw [land] at step
    omega
  · rw [ite_eq_right phase]
    have land : spinPair x (t - m) (t + d + 1 - m) (c - m) (c + 1 - d - m) =
        -1 + 2 * shiftBit (Ld x e (j + 1)) d (t - m) := by
      unfold spinPair
      rw [site (j + 1) (t - m) (c - m) (by omega),
        site (j + 3) (t + d + 1 - m) (c + 1 - d - m) (by omega),
        show t + d + 1 - m = t - m + d + 1 by omega, turn _ (by omega)]
      unfold shiftBit bit
      cases Ld x e (j + 1) (t - m) <;> cases Ld x e (j + 1) (t - m + d) <;> decide
    rw [land] at step
    omega

/-- The first landing on wheel `j + 1` at or after tick `a`. -/
def firstDriver (e : Int) (j : Nat) (c : Int) (a : Nat) : Nat :=
  landingTime e j c a + if ((a : Int) + (c - e) - j) % 2 = 0 then 1 else 0

private theorem pair_reading (x : Int → Bool) (e c : Int) (j d a : Nat)
    (ha : j + (c - e).natAbs ≤ a) (i : Nat) :
    landingBit x e j c d (a + 2 * i) + landingBit x e j c d (a + 2 * i + 1) =
      shiftBit (Ld x e (j + 1)) d (firstDriver e j c a + i) := by
  have two := steps_le (e := e) (c := c) (j := j) (t := a) ha
  have s1 : steps (c - e) j (a + 2 * i) = steps (c - e) j a + i := by unfold steps at two ⊢; omega
  unfold landingBit firstDriver landingTime
  rw [s1]
  by_cases h : ((a : Int) + (c - e) - j) % 2 = 0
  · have s2 : steps (c - e) j (a + 2 * i + 1) = steps (c - e) j a + i := by
      unfold steps at two ⊢; omega
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h, s2,
      show a + 2 * i + 1 - (steps (c - e) j a + i) = a - steps (c - e) j a + 1 + i by omega]
    simp
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h,
      show a + 2 * i - (steps (c - e) j a + i) = a - steps (c - e) j a + 0 + i by omega]
    simp

theorem landing_sum (x : Int → Bool) (e c : Int) (j d a n : Nat) (ha : j + (c - e).natAbs ≤ a) :
    sumTo (fun i => landingBit x e j c d (a + i)) (2 * n) =
      sumTo (fun i => shiftBit (Ld x e (j + 1)) d (firstDriver e j c a + i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, show 2 * n + 2 = (2 * n + 1) + 1 by omega, sumTo_succ, sumTo_succ,
      sumTo_succ, ih, Int.add_assoc, ← Nat.add_assoc, pair_reading x e c j d a ha]

private theorem driver_late {e c : Int} {j s p a : Nat}
    (ha : j + 2 * (s + p + 1) + (c - e).natAbs ≤ a) : s ≤ firstDriver e j c a := by
  have two := steps_le (e := e) (c := c) (j := j) (t := a) (by omega)
  unfold firstDriver landingTime
  split <;> omega

/-- In every column, over every late `2 * p` ticks after a doubling at clock `p`, the lag-two product
minus twice the charge after the cut sums to `2 * b - 2 * p`, with the same `b` each time and `b`
congruent to `d` modulo two. -/
theorem block_sum {x : Int → Bool} {e : Int} {j s p : Nat} (c : Int) (d : Nat)
    (h : Doubles x e j s p) :
    ∃ b : Int, b % 2 = (d : Int) % 2 ∧ ∀ a, j + 2 * (s + p + 1) + (c - e).natAbs ≤ a →
      sumTo (fun i => spinPair x (a + i) (a + i + d + 1) c (c + 1 - d) -
        2 * charge x e j c d (a + i)) (2 * p) = 2 * b - 2 * p := by
  refine ⟨sumTo (fun i => shiftBit (Ld x e (j + 1)) d (s + i)) p,
    shift_count h.2 (Nat.le_refl s) d, fun a ha => ?_⟩
  have rest : ∀ i, i < 2 * p → spinPair x (a + i) (a + i + d + 1) c (c + 1 - d) -
      2 * charge x e j c d (a + i) = -1 + 2 * landingBit x e j c d (a + i) := fun i _ => by
    have := boundary_reading (c := c) (t := a + i) d h (by omega)
    omega
  have lin (f : Nat → Int) (n : Nat) :
      sumTo (fun i => -1 + 2 * f i) n = -(n : Int) + 2 * sumTo f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumTo_succ, sumTo_succ, ih]; omega
  have moved := period_shift (h := shiftBit (Ld x e (j + 1)) d) (u := s)
    (fun k hk => shift_period h.2 d k hk) (firstDriver e j c a - s)
  rw [Nat.add_sub_of_le (driver_late ha)] at moved
  rw [sumTo_congr _ _ _ rest, lin, landing_sum x e c j d a p (by omega), moved]
  omega

/-! ## Strips between two cuts -/

/-- The charge after cut `j` minus the charge after cut `k`. -/
def strip (x : Int → Bool) (e : Int) (j k : Nat) (c : Int) (d t : Nat) : Int :=
  charge x e j c d t - charge x e k c d t

theorem strip_tick {x : Int → Bool} {e c : Int} {j k s S p q d t : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hjt : j + 2 * (s + p + 1) + (c - e).natAbs ≤ t) (hkt : k + 2 * (S + q + 1) + (c - e).natAbs ≤ t) :
    strip x e j k c d t = landingBit x e k c d t - landingBit x e j c d t := by
  have h := boundary_reading d hj hjt
  have g := boundary_reading d hk hkt
  unfold strip
  omega

theorem strip_sum {x : Int → Bool} {e c : Int} {j k s S p q d a : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hja : j + 2 * (s + p + 1) + (c - e).natAbs ≤ a) (hka : k + 2 * (S + q + 1) + (c - e).natAbs ≤ a)
    (n : Nat) :
    sumTo (fun i => strip x e j k c d (a + i)) (2 * n) =
      sumTo (fun i => shiftBit (Ld x e (k + 1)) d (firstDriver e k c a + i)) n -
      sumTo (fun i => shiftBit (Ld x e (j + 1)) d (firstDriver e j c a + i)) n := by
  rw [sumTo_congr _ _ _ (fun i _ => strip_tick hj hk (by omega : j + 2 * (s + p + 1) +
    (c - e).natAbs ≤ a + i) (by omega : k + 2 * (S + q + 1) + (c - e).natAbs ≤ a + i)), sumTo_sub,
    landing_sum _ _ _ _ _ _ _ (by omega), landing_sum _ _ _ _ _ _ _ (by omega)]

/-- Over a common multiple `n = p * v = q * w` of the clocks, every late window of `2 * n` ticks has a
strip sum of parity `(w - v) * d`. -/
theorem strip_parity {x : Int → Bool} {e c : Int} {j k s S p q d a n v w : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hja : j + 2 * (s + p + 1) + (c - e).natAbs ≤ a) (hka : k + 2 * (S + q + 1) + (c - e).natAbs ≤ a)
    (left : n = p * v) (right : n = q * w) :
    sumTo (fun i => strip x e j k c d (a + i)) (2 * n) % 2 =
      (((w : Int) - (v : Int)) * (d : Int)) % 2 := by
  have ju := driver_late (e := e) (c := c) (j := j) (s := s) (p := p) hja
  have ku := driver_late (e := e) (c := c) (j := k) (s := S) (p := q) hka
  have small :=
    periodic_window (h := shiftBit (Ld x e (j + 1)) d) (u := firstDriver e j c a)
      (per := fun u hu => shift_period hj.2 d u (by omega : s ≤ u)) v
  have large :=
    periodic_window (h := shiftBit (Ld x e (k + 1)) d) (u := firstDriver e k c a)
      (per := fun u hu => shift_period hk.2 d u (by omega : S ≤ u)) w
  rw [← left] at small
  rw [← right] at large
  rw [strip_sum hj hk hja hka, small, large, Int.sub_emod, Int.mul_emod (w : Int),
    Int.mul_emod (v : Int), shift_count hk.2 ku, shift_count hj.2 ju, ← Int.mul_emod,
    ← Int.mul_emod, ← Int.sub_emod, ← Int.sub_mul]

theorem landing_period {x : Int → Bool} {e c : Int} {j s p d t : Nat}
    (h : Doubles x e j s p) (ht : j + 2 * (s + p + 1) + (c - e).natAbs ≤ t) :
    landingBit x e j c d (t + 2 * p) = landingBit x e j c d t := by
  have two := steps_le (e := e) (c := c) (j := j) (t := t) (by omega)
  have st : steps (c - e) j (t + 2 * p) = steps (c - e) j t + p := by unfold steps at two ⊢; omega
  unfold landingBit landingTime
  rw [st, show ((t + 2 * p : Nat) : Int) + (c - e) - j = (t : Int) + (c - e) - j + 2 * p by omega,
    Int.add_mul_emod_self_left, show t + 2 * p - (steps (c - e) j t + p) = t - steps (c - e) j t + p by
      omega, shift_period h.2 d _ (by omega)]

theorem strip_period {x : Int → Bool} {e c : Int} {j k s S p q d t : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hjt : j + 2 * (s + p + 1) + (c - e).natAbs ≤ t) (hkt : k + 2 * (S + q + 1) + (c - e).natAbs ≤ t)
    (divides : p ∣ q) : strip x e j k c d (t + 2 * q) = strip x e j k c d t := by
  obtain ⟨m, eq⟩ := divides
  have multiple (r : Nat) : landingBit x e j c d (t + 2 * (p * r)) = landingBit x e j c d t := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Nat.mul_add, ← Nat.add_assoc, landing_period hj (by omega), ih]
  rw [strip_tick hj hk (by omega) (by omega), strip_tick hj hk hjt hkt, landing_period hk hkt, eq,
    multiple]

/-- If `p` divides `q`, the strip sums to the same integer over every late `2 * q` ticks. It is odd for
odd `d` and even `q / p`. -/
theorem strip_drift {x : Int → Bool} {e c : Int} {j k s S p q d a : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hja : j + 2 * (s + p + 1) + (c - e).natAbs ≤ a) (hka : k + 2 * (S + q + 1) + (c - e).natAbs ≤ a)
    (divides : p ∣ q) :
    ∃ drift : Int, (d % 2 = 1 → (∃ l, q = p * (2 * l)) → drift % 2 = 1) ∧ ∀ t ≥ a, ∀ m,
      sumTo (fun i => strip x e j k c d (t + i)) ((2 * q) * m) = (m : Int) * drift := by
  refine ⟨sumTo (fun i => strip x e j k c d (a + i)) (2 * q), fun odd ⟨l, hl⟩ => ?_, fun t ht m => ?_⟩
  · rw [strip_parity hj hk hja hka hl (Nat.mul_one q).symm, Int.mul_emod,
      show ((1 : Nat) : Int) - ((2 * l : Nat) : Int) = 1 - 2 * l by omega,
      show (d : Int) % 2 = 1 by omega]
    omega
  · have per (u : Nat) (hu : a ≤ u) : strip x e j k c d (u + 2 * q) = strip x e j k c d u :=
      strip_period hj hk (by omega) (by omega) divides
    have moved := period_shift per (t - a)
    rw [Nat.add_sub_of_le ht] at moved
    rw [periodic_window (u := t) (fun u hu => per u (by omega)) m, moved]

/-- Every row with a leftmost black cell has, in every column, cuts at every clock `p` and at every even
multiple `q` of it whose strips sum to the same odd integer over every late `2 * q` ticks, for every
odd `d`. -/
theorem strips_exist {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false)
    (root : x e = true) (c : Int) {p l d : Nat} (hp : 0 < p) (hl : 0 < l) (odd : d % 2 = 1) :
    ∃ j k a, (∃ s, Doubles x e j s p) ∧ (∃ S, Doubles x e k S (p * (2 * l))) ∧
      ∃ drift : Int, drift % 2 = 1 ∧ ∀ t ≥ a, ∀ n,
        sumTo (fun i => strip x e j k c d (t + i)) ((2 * (p * (2 * l))) * n) = (n : Int) * drift := by
  obtain ⟨j, s, hj⟩ := exists_clock west root hp
  obtain ⟨k, S, hk⟩ := exists_clock west root (p := p * (2 * l)) (Nat.mul_pos hp (by omega))
  obtain ⟨drift, hd, sums⟩ := strip_drift (c := c) (d := d) hj hk (Nat.le_max_left _ _)
    (Nat.le_max_right (j + 2 * (s + p + 1) + (c - e).natAbs) _) ⟨2 * l, rfl⟩
  exact ⟨j, k, _, ⟨s, hj⟩, ⟨S, hk⟩, drift, hd odd ⟨l, rfl⟩, sums⟩

end Ruliology.CellularAutomata.Rule30LagTwoStrips
