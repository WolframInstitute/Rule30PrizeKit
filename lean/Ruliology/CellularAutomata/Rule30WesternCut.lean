module

public import Ruliology.CellularAutomata.Rule30AntitheticGreenAndTauberian
public import Ruliology.CellularAutomata.Rule30ClockReach
public import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
public import Ruliology.CellularAutomata.Rule30RootedWhiteReturns
public import Ruliology.CellularAutomata.Rule30P2Bridge

/-!
# What the settled western wheels leave of a column's balance and periods

Write black as `+1` and white as `-1`. By the identity `spin_ray` of
`Rule30AntitheticGreenAndTauberian`, the balance of a column is twice a signed count of `100` and
`000` on the backward rays that run down and west from it. Each ray enters the western wheels, the
moving diagonals `Ld x e j` counted from a site `e`, which settle to periodic words when the row has
a leftmost black cell. Here the rays are cut at a wheel `J`: `eastCharge x e J c n` keeps only the
count on wheels after `J`, and `rest` is what it leaves of the column's balance.

* `prefix_drift`: if wheels `J` and `J + 1` repeat every `P` ticks, `P` even, then in every column
  the rests add up to exactly `±(altSum J - altSum (J + 1))` over every later `2 * P` ticks, where
  `altSum` is the wheel's alternating sum over one period. No left edge is needed.
* `rest_bounded_iff`: their running sum is bounded exactly when the two alternating sums are equal.
* `doubling_window`: where wheel `J` settles to white and wheel `J + 1` is then complemented every
  `p` ticks, `p` positive and even, the cuts at `J`, `J + 1` and `J + 2` leave at most `p + 1` over
  every later window of every column. `doubling_total` bounds what they leave from the start. By
  `strip_window` the charge on the wheels between two doublings is bounded over every later window.
* `exists_doubling`: every row with a leftmost black cell has such wheels beyond any depth, and
  `doubling_early` dates them: a doubling of wheel `J` at clock `p` has settled by tick `J * p`.
  `exists_clock`: it has one at every positive clock `p`, even or odd.
* `balance_along`, `balance_slow`: along any choice of doublings `J n` with clocks `p n` and
  `J n * p n = o(n)`, fixed or growing, a column has density one half exactly when its charge after
  the cut is `o(n)`.
* `weighted_window`, `weighted_balance_iff`: the same holds for every bounded weight whose period is
  not divisible by four, such as `(-1) ^ t` or a residue class modulo an odd number. The three cuts
  leave a bounded amount of the weighted rests, so the weighted balance of a column is `o(n)` exactly
  when the weighted charge after the cut is. `rest_frozen`: modulo four it fails. A wheel of one
  colour fixes the rest on two classes of ticks, where the colour is read from the charge alone.
* `period_beyond`, `periodic_iff_beyond`: after any wheel `J`, doubling or not, a column is
  eventually periodic exactly when `eastDefect`, its tick-by-tick count on the wheels after `J`, is.
* `problem1_iff_beyond`, `problem2_iff_beyond`: the centre column of the single seed.

These equivalences say where a bias or a period would have to come from. They do not bound the
charge after the cut or exclude its periods, and Problems 1 and 2 stay open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WesternCut

open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteDiagonals
open Rule30AgedLeftDiagonals (Recurrence PeriodFrom period_mono period_mul uniform_period Ld_recurrence)
open Rule30AntitheticGreenAndTauberian (spinValP2 altSignP2 altSignP2_natAbs altSignP2_add
  altSignP2_even rayDefect rayDefect_natAbs_le spin_ray)
open Rule30P2Bridge (sumTo sumTo_add sumTo_congr sumTo_mul_left natAbs_sumTo_le z sign ones
  signedSum_eq blackCountFor_eq_ones)
open Rule30LeftReset (reset_periodic)
open Rule30LeftAntiPeriod (white_period_or_antiperiodic post_white_complement per_down_all blackCountFor
  HalfDensity halfDensity_center_iff)

/-! ### Sums and signs -/

/-- `f n = o(n)`, in the form used by `Rule30Prize.Problem2`. -/
def Sublinear (f : Nat → Int) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (f n).natAbs ≤ n

theorem spin_not (b : Bool) : spinValP2 (!b) = -spinValP2 b := by cases b <;> rfl

theorem signed_abs (m : Nat) (b : Bool) : (altSignP2 m * spinValP2 b).natAbs = 1 := by
  rw [Int.natAbs_mul, altSignP2_natAbs]; cases b <;> rfl

theorem sumTo_sub (f g : Nat → Int) (n : Nat) :
    sumTo (fun i => f i - g i) n = sumTo f n - sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih]; omega

/-- Any window of a sequence with `h (k + p) = -h k` and values at most `B` in size sums to at most
`p * B` in size, whatever its length. -/
theorem anti_window_le {h : Nat → Int} {p u B : Nat} (hp : 0 < p)
    (small : ∀ k, u ≤ k → (h k).natAbs ≤ B) (anti : ∀ k, u ≤ k → h (k + p) = -h k) (n : Nat) :
    (sumTo (fun i => h (u + i)) n).natAbs ≤ p * B := by
  have part (m l : Nat) : (sumTo (fun i => h (u + m + i)) l).natAbs ≤ l * B := by
    induction l with
    | zero => simp [sumTo]
    | succ l ih =>
      rw [Rule30P2Bridge.sumTo_succ, Nat.succ_mul]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih (small _ (by omega)))
  have flip (l : Nat) : sumTo (fun i => h (u + (p + i))) l = -sumTo (fun i => h (u + i)) l := by
    have e : sumTo (fun i => h (u + (p + i))) l = sumTo (fun i => (-1) * h (u + i)) l :=
      sumTo_congr _ _ _ fun i _ => by
        rw [show u + (p + i) = u + i + p by omega, anti _ (by omega)]; omega
    rw [e, sumTo_mul_left]; omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases le : n ≤ p
    · have := part 0 n
      simp only [Nat.add_zero] at this
      exact Nat.le_trans this (Nat.mul_le_mul_right B le)
    obtain ⟨m, rfl⟩ : ∃ m, n = p + m := ⟨n - p, by omega⟩
    have cut : sumTo (fun i => h (u + i)) (p + m) =
        sumTo (fun i => h (u + i)) p - sumTo (fun i => h (u + i)) m := by
      rw [sumTo_add (fun i => h (u + i)) p m, flip m]; omega
    by_cases lt : m ≤ p
    · obtain ⟨l, rfl⟩ : ∃ l, p = m + l := ⟨p - m, by omega⟩
      have tail := part m l
      have whole := sumTo_add (fun i => h (u + i)) m l
      simp only [← Nat.add_assoc] at whole
      have : l * B ≤ (m + l) * B := Nat.mul_le_mul_right B (by omega)
      rw [cut, whole]; omega
    · obtain ⟨l, rfl⟩ : ∃ l, m = p + l := ⟨m - p, by omega⟩
      have again : sumTo (fun i => h (u + i)) (p + l) =
          sumTo (fun i => h (u + i)) p - sumTo (fun i => h (u + i)) l := by
        rw [sumTo_add (fun i => h (u + i)) p l, flip l]; omega
      have := ih l (by omega)
      rw [cut, again]; omega

/-- Any window of a sequence with `h (k + p) = -h k` and values at most one in size sums to
at most `p` in size, whatever its length. -/
theorem anti_window {h : Nat → Int} {p u : Nat} (hp : 0 < p)
    (one : ∀ k, u ≤ k → (h k).natAbs ≤ 1) (anti : ∀ k, u ≤ k → h (k + p) = -h k) (n : Nat) :
    (sumTo (fun i => h (u + i)) n).natAbs ≤ p := by
  have := anti_window_le hp one anti n
  rwa [Nat.mul_one] at this

/-- A periodic sequence gains the same amount over each period. -/
theorem periodic_window {h : Nat → Int} {P u : Nat} (per : ∀ k, u ≤ k → h (k + P) = h k) (n : Nat) :
    sumTo (fun i => h (u + i)) (P * n) = n * sumTo (fun i => h (u + i)) P := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    have back (m i : Nat) : h (u + (P * m + i)) = h (u + i) := by
      induction m with
      | zero => simp
      | succ m im =>
        rw [Nat.mul_succ, show u + (P * m + P + i) = u + (P * m + i) + P by omega,
          per _ (by omega), im]
    rw [Nat.mul_succ, sumTo_add, ih, sumTo_congr _ _ _ (fun i _ => back n i), Int.natCast_add,
      Int.add_mul]
    omega

/-- The sum over one period does not depend on where the period starts. -/
theorem period_shift {h : Nat → Int} {P u : Nat} (per : ∀ k, u ≤ k → h (k + P) = h k) (m : Nat) :
    sumTo (fun i => h (u + m + i)) P = sumTo (fun i => h (u + i)) P := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have a := sumTo_add (fun i => h (u + m + i)) P 1
    have b := sumTo_add (fun i => h (u + m + i)) 1 P
    rw [Nat.add_comm 1 P, a] at b
    simp only [sumTo, Nat.add_zero, Int.zero_add] at b
    rw [per (u + m) (by omega), ih] at b
    have e : sumTo (fun i => h (u + (m + 1) + i)) P = sumTo (fun i => h (u + m + (1 + i))) P :=
      sumTo_congr _ _ _ fun i _ => by rw [show u + (m + 1) + i = u + m + (1 + i) by omega]
    omega

/-! ### The charge after a cut -/

/-- How far the ray from `(t, e + d)` runs before it meets wheel `J` or `J + 1`, where wheel `j`
is the diagonal `e - t + j`. -/
def steps (d : Int) (J t : Nat) : Nat := ((t + d - J) / 2).toNat

/-- The signed count on the ray from tick `t` of column `c`, on wheels after `J` only. -/
def eastDefect (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (t : Nat) : Int :=
  rayDefect x t c (steps (c - e) J t)

/-- The charge of column `c` over its first `n` ticks, counted only on wheels after `J`. -/
def eastCharge (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (n : Nat) : Int :=
  sumTo (eastDefect x e J c) n

/-- What the charge on wheels after `J` leaves of the reading of column `c` at tick `t`. -/
def rest (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (t : Nat) : Int :=
  spinValP2 (evol x t c) - 2 * eastDefect x e J c t

/-- The rest is one signed reading of wheel `J` or `J + 1`. -/
theorem rest_eq (x : Int → Bool) (e c : Int) (J t : Nat) (h : (c - e) - J ≤ t) :
    rest x e J c t =
      altSignP2 (steps (c - e) J t) *
        spinValP2 (evol x (t - steps (c - e) J t) (c - steps (c - e) J t)) := by
  have := spin_ray x (steps (c - e) J t) t c (by unfold steps; omega)
  unfold rest eastDefect; omega

theorem rest_abs (x : Int → Bool) (e c : Int) (J t : Nat) (h : (c - e) - J ≤ t) :
    (rest x e J c t).natAbs ≤ 1 := by
  rw [rest_eq x e c J t h, signed_abs]; omega

/-- From the start the rests of a column add up to at most the elapsed time, plus a constant for the
ticks at which the ray would leave the past. -/
theorem rest_prefix (x : Int → Bool) (e c : Int) (J n : Nat) :
    (sumTo (rest x e J c) n).natAbs ≤ n + min n (c - e).natAbs * (2 * (c - e).natAbs) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo]
    by_cases early : n < (c - e).natAbs
    · have ray := rayDefect_natAbs_le x (steps (c - e) J n) n c
      have far : steps (c - e) J n ≤ (c - e).natAbs := by unfold steps; omega
      have one : (spinValP2 (evol x n c)).natAbs = 1 := by cases evol x n c <;> rfl
      have now : (rest x e J c n).natAbs ≤ 1 + 2 * (c - e).natAbs := by
        unfold rest eastDefect; omega
      rw [show min (n + 1) (c - e).natAbs = min n (c - e).natAbs + 1 by omega, Nat.add_mul]
      omega
    · have now := rest_abs x e c J n (by omega)
      rw [show min (n + 1) (c - e).natAbs = min n (c - e).natAbs by omega]
      omega

/-- The signed readings of one wheel along the cut, with time offset `K`. -/
def reading (w : Nat → Bool) (K : Int) (k : Nat) : Int := altSignP2 k * spinValP2 (w (k + K).toNat)

/-- Along a column, the rest reads wheels `J` and `J + 1` in turn, each once per tick of its own. -/
theorem window_split (x : Int → Bool) (e c : Int) (J a n : Nat)
    (h : J ≤ a + (c - e)) (h' : (c - e) - J ≤ a) :
    let q := (a + (c - e) - J).toNat
    let K := (J : Int) - (c - e)
    sumTo (fun i => rest x e J c (a + i)) n =
      sumTo (fun i => reading (Ld x e J) K ((q + 1) / 2 + i)) ((q + n + 1) / 2 - (q + 1) / 2) +
      sumTo (fun i => reading (Ld x e (J + 1)) (K + 1) (q / 2 + i)) ((q + n) / 2 - q / 2) := by
  intro q K
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo]
    rw [ih, rest_eq x e c J (a + n) (by omega)]
    have st : steps (c - e) J (a + n) = (q + n) / 2 := by unfold steps; omega
    rw [st]
    by_cases even : (q + n) % 2 = 0
    · rw [show (q + (n + 1) + 1) / 2 - (q + 1) / 2 = (q + n + 1) / 2 - (q + 1) / 2 + 1 by omega,
        show (q + (n + 1)) / 2 - q / 2 = (q + n) / 2 - q / 2 by omega]
      simp only [sumTo]
      have r : reading (Ld x e J) K ((q + 1) / 2 + ((q + n + 1) / 2 - (q + 1) / 2)) =
          altSignP2 ((q + n) / 2) *
            spinValP2 (evol x (a + n - (q + n) / 2) (c - ((q + n) / 2 : Nat))) := by
        unfold reading Ld
        rw [show (q + 1) / 2 + ((q + n + 1) / 2 - (q + 1) / 2) = (q + n) / 2 by omega,
          show (((q + n) / 2 : Nat) + K).toNat = a + n - (q + n) / 2 by omega,
          show e - ((a + n - (q + n) / 2 : Nat) : Int) + (J : Int) = c - ((q + n) / 2 : Nat) by omega]
      omega
    · rw [show (q + (n + 1) + 1) / 2 - (q + 1) / 2 = (q + n + 1) / 2 - (q + 1) / 2 by omega,
        show (q + (n + 1)) / 2 - q / 2 = (q + n) / 2 - q / 2 + 1 by omega]
      simp only [sumTo]
      have r : reading (Ld x e (J + 1)) (K + 1) (q / 2 + ((q + n) / 2 - q / 2)) =
          altSignP2 ((q + n) / 2) *
            spinValP2 (evol x (a + n - (q + n) / 2) (c - ((q + n) / 2 : Nat))) := by
        unfold reading Ld
        rw [show q / 2 + ((q + n) / 2 - q / 2) = (q + n) / 2 by omega,
          show (((q + n) / 2 : Nat) + (K + 1)).toNat = a + n - (q + n) / 2 by omega,
          show e - ((a + n - (q + n) / 2 : Nat) : Int) + ((J + 1 : Nat) : Int) =
            c - ((q + n) / 2 : Nat) by omega]
      omega

/-! ### The exact drift of a cut -/

/-- The alternating sum of a wheel over one period, `Σ (-1)^τ w(τ)` for `S ≤ τ < S + P`. -/
def altSum (w : Nat → Bool) (S P : Nat) : Int :=
  sumTo (fun i => altSignP2 (S + i) * spinValP2 (w (S + i))) P

theorem reading_period {w : Nat → Bool} {S P : Nat} {K : Int} (even : P % 2 = 0)
    (per : PeriodFrom w S P) (k : Nat) (hk : S ≤ k + K) :
    reading w K (k + P) = reading w K k := by
  unfold reading
  rw [altSignP2_add, altSignP2_even even, Int.mul_one,
    show ((k + P : Nat) + K).toNat = (k + K).toNat + P by omega, per _ (by omega)]

/-- One period of readings is the wheel's alternating sum, up to the sign of the offset. -/
theorem reading_total {w : Nat → Bool} {S P : Nat} {K : Int} (even : P % 2 = 0)
    (per : PeriodFrom w S P) (u : Nat) (hu : S ≤ u + K) :
    sumTo (fun i => reading w K (u + i)) P = altSignP2 K.natAbs * altSum w S P := by
  let g := fun k => altSignP2 k * spinValP2 (w k)
  have gper : ∀ k, S ≤ k → g (k + P) = g k := fun k hk => by
    show altSignP2 (k + P) * spinValP2 (w (k + P)) = altSignP2 k * spinValP2 (w k)
    rw [altSignP2_add, altSignP2_even even, Int.mul_one, per _ hk]
  have base := period_shift gper ((u + K).toNat - S)
  have sign (i : Nat) : altSignP2 (u + i) = altSignP2 K.natAbs * altSignP2 ((u + K).toNat + i) := by
    rw [← altSignP2_add]
    by_cases neg : K < 0
    · rw [show K.natAbs + ((u + K).toNat + i) = u + i by omega]
    · rw [show K.natAbs + ((u + K).toNat + i) = u + i + (K.natAbs + K.natAbs) by omega,
        altSignP2_add (u + i), altSignP2_even (m := K.natAbs + K.natAbs) (by omega), Int.mul_one]
  unfold altSum
  rw [← base, ← sumTo_mul_left]
  apply sumTo_congr
  intro i _
  unfold reading
  rw [sign, Int.mul_assoc, show ((u + i : Nat) + K).toNat = (u + K).toNat + i by omega,
    show S + ((u + K).toNat - S) + i = (u + K).toNat + i by omega]

/-- If wheels `J` and `J + 1` repeat every `P` ticks, `P` even, the rest repeats every `2 * P`. -/
theorem rest_period (x : Int → Bool) (e c : Int) {J S P : Nat} (even : P % 2 = 0)
    (h0 : PeriodFrom (Ld x e J) S P) (h1 : PeriodFrom (Ld x e (J + 1)) S P) (t : Nat)
    (ht : 2 * S + J + (c - e).natAbs ≤ t) : rest x e J c (t + 2 * P) = rest x e J c t := by
  obtain ⟨m, hm⟩ : ∃ m, m = steps (c - e) J t := ⟨_, rfl⟩
  have next : steps (c - e) J (t + 2 * P) = m + P := by unfold steps at *; omega
  have site (j : Nat) (hj : (j : Int) = c - e + t - 2 * m) (u : Nat) :
      evol x (t - m + u) (c - m - u) = Ld x e j (t - m + u) := by
    unfold Ld; congr 1; unfold steps at hm; omega
  rw [rest_eq x e c J _ (by omega), rest_eq x e c J t (by omega), next, ← hm, altSignP2_add,
    altSignP2_even even, Int.mul_one, show t + 2 * P - (m + P) = t - m + P by unfold steps at hm; omega,
    show c - ((m + P : Nat) : Int) = c - m - (P : Nat) by omega]
  have now (j : Nat) (hj : (j : Int) = c - e + t - 2 * m) :
      evol x (t - m) (c - m) = Ld x e j (t - m) := by
    have := site j hj 0
    rwa [Nat.add_zero, show c - (m : Int) - ((0 : Nat) : Int) = c - m by omega] at this
  rcases (by unfold steps at hm; omega : (J : Int) = c - e + t - 2 * m ∨
      ((J + 1 : Nat) : Int) = c - e + t - 2 * m) with j | j
  · rw [now _ j, site _ j, h0 _ (by unfold steps at hm; omega)]
  · rw [now _ j, site _ j, h1 _ (by unfold steps at hm; omega)]

/-- The drift law: let wheels `J` and `J + 1` of any row repeat every `P` ticks from tick `S`,
with `P` even. In every column, from an explicit tick, the rests over each `2 * P` ticks add up
to the same amount: up to sign, the difference of the two alternating sums. -/
theorem prefix_drift (x : Int → Bool) (e c : Int) {J S P : Nat} (even : P % 2 = 0)
    (h0 : PeriodFrom (Ld x e J) S P) (h1 : PeriodFrom (Ld x e (J + 1)) S P)
    (a : Nat) (ha : 2 * S + J + (c - e).natAbs ≤ a) (n : Nat) :
    sumTo (fun i => rest x e J c (a + i)) (2 * P * n) =
      n * (altSignP2 (J + (c - e).natAbs) * (altSum (Ld x e J) S P - altSum (Ld x e (J + 1)) S P)) := by
  have split := window_split x e c J a (2 * P * n) (by omega) (by omega)
  simp only at split
  have mul : 2 * P * n = P * n + P * n := by rw [Nat.mul_assoc]; omega
  have sgn : altSignP2 ((J : Int) - (c - e)).natAbs = altSignP2 (J + (c - e).natAbs) := by
    obtain ⟨m, hm⟩ : ∃ m, J + (c - e).natAbs = ((J : Int) - (c - e)).natAbs + (m + m) :=
      ⟨(J + (c - e).natAbs - ((J : Int) - (c - e)).natAbs) / 2, by omega⟩
    rw [hm, altSignP2_add, altSignP2_even (m := m + m) (by omega), Int.mul_one]
  have sgn' : altSignP2 ((J : Int) - (c - e) + 1).natAbs = -altSignP2 (J + (c - e).natAbs) := by
    rw [show -altSignP2 (J + (c - e).natAbs) = altSignP2 (J + (c - e).natAbs + 1) from rfl]
    by_cases neg : (J : Int) - (c - e) < 0
    · obtain ⟨m, hm⟩ : ∃ m, J + (c - e).natAbs + 1 =
          ((J : Int) - (c - e) + 1).natAbs + (m + m) :=
        ⟨(J + (c - e).natAbs + 1 - ((J : Int) - (c - e) + 1).natAbs) / 2, by omega⟩
      rw [hm, altSignP2_add, altSignP2_even (m := m + m) (by omega), Int.mul_one]
    · rw [show ((J : Int) - (c - e) + 1).natAbs = ((J : Int) - (c - e)).natAbs + 1 by omega]
      simp only [altSignP2]; rw [sgn]
  rw [split]
  rw [show ((a + (c - e) - J).toNat + 2 * P * n + 1) / 2 - ((a + (c - e) - J).toNat + 1) / 2 =
      P * n by omega,
    show ((a + (c - e) - J).toNat + 2 * P * n) / 2 - (a + (c - e) - J).toNat / 2 = P * n by omega]
  rw [periodic_window (fun k hk => reading_period even h0 k (by omega)),
    periodic_window (fun k hk => reading_period even h1 k (by omega)),
    reading_total even h0 _ (by omega), reading_total even h1 _ (by omega), sgn, sgn']
  rw [Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.mul_neg]; omega

/-- The rests of a cut have a bounded running sum exactly when its two wheels have the same
alternating sum. -/
theorem rest_bounded_iff (x : Int → Bool) (e c : Int) {J S P : Nat} (hP : 0 < P)
    (even : P % 2 = 0) (h0 : PeriodFrom (Ld x e J) S P) (h1 : PeriodFrom (Ld x e (J + 1)) S P) :
    (∃ C, ∀ n, (sumTo (rest x e J c) n).natAbs ≤ C) ↔
      altSum (Ld x e J) S P = altSum (Ld x e (J + 1)) S P := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * S + J + (c - e).natAbs := ⟨_, rfl⟩
  have drift := prefix_drift x e c even h0 h1 a (by omega)
  constructor
  · rintro ⟨C, hC⟩
    apply Classical.byContradiction
    intro ne
    let v := altSignP2 (J + (c - e).natAbs) * (altSum (Ld x e J) S P - altSum (Ld x e (J + 1)) S P)
    have big : 1 ≤ v.natAbs := by
      show 1 ≤ (altSignP2 _ * _).natAbs
      rw [Int.natAbs_mul, altSignP2_natAbs]; omega
    have far := hC (a + 2 * P * (2 * C + 1))
    rw [sumTo_add, drift] at far
    have near := hC a
    have grow : 2 * C + 1 ≤ (((2 * C + 1 : Nat) : Int) * v).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      simpa using Nat.mul_le_mul_left (2 * C + 1) big
    have : (((2 * C + 1 : Nat) : Int) * v).natAbs ≤ 2 * C := by
      show (((2 * C + 1 : Nat) : Int) * (altSignP2 _ * _)).natAbs ≤ 2 * C
      omega
    omega
  · intro eq
    rw [eq] at drift
    simp only [Int.sub_self, Int.mul_zero] at drift
    obtain ⟨M, hM⟩ : ∃ M, M = (c - e).natAbs * (2 * (c - e).natAbs) := ⟨_, rfl⟩
    have start (n : Nat) : (sumTo (rest x e J c) n).natAbs ≤ n + M := by
      have := rest_prefix x e c J n
      have := Nat.mul_le_mul_right (2 * (c - e).natAbs) (Nat.min_le_right n (c - e).natAbs)
      omega
    refine ⟨a + M + 2 * P, fun n => ?_⟩
    by_cases le : n ≤ a
    · have := start n; omega
    have whole := start a
    have cut : n = a + (2 * P * ((n - a) / (2 * P)) + (n - a) % (2 * P)) := by
      rw [Nat.div_add_mod]; omega
    have small : (sumTo (fun i => rest x e J c (a + (2 * P * ((n - a) / (2 * P)) + i)))
        ((n - a) % (2 * P))).natAbs ≤ (n - a) % (2 * P) :=
      natAbs_sumTo_le _ _ fun i => rest_abs x e c J _ (by omega)
    have lt := Nat.mod_lt (n - a) (show 0 < 2 * P by omega)
    rw [cut, sumTo_add, sumTo_add, drift]; omega

/-! ### Period doublings -/

/-- Wheel `J` stays white from tick `S` and wheel `J + 1` is complemented every `p` ticks. -/
def Doubles (x : Int → Bool) (e : Int) (J S p : Nat) : Prop :=
  (∀ t, S ≤ t → Ld x e J t = false) ∧ ∀ t, S ≤ t → Ld x e (J + 1) (t + p) = !Ld x e (J + 1) t

theorem reading_anti {w : Nat → Bool} {S p : Nat} {K : Int} (even : p % 2 = 0)
    (anti : ∀ t, S ≤ t → w (t + p) = !w t) (k : Nat) (hk : S ≤ k + K) :
    reading w K (k + p) = -reading w K k := by
  unfold reading
  rw [altSignP2_add, altSignP2_even even, Int.mul_one,
    show ((k + p : Nat) + K).toNat = (k + K).toNat + p by omega, anti _ (by omega), spin_not,
    Int.mul_neg]

theorem reading_still {w : Nat → Bool} {S : Nat} {K : Int} {b : Bool}
    (still : ∀ t, S ≤ t → w t = b) (k : Nat) (hk : S ≤ k + K) :
    reading w K (k + 1) = -reading w K k := by
  unfold reading
  rw [still _ (by omega), still _ (by omega)]
  simp only [altSignP2]; rw [Int.neg_mul]

/-- After a doubling the next wheel turns black for good and the one after it repeats the doubled
wheel in the opposite colour, one tick later. -/
theorem after_doubling {x : Int → Bool} {e : Int} {J S p : Nat} (h : Doubles x e J S p) :
    (∀ t, S + p + 1 ≤ t → Ld x e (J + 2) t = true) ∧
    (∀ t, S + p + 1 ≤ t → Ld x e (J + 3) (t + 1) = !Ld x e (J + 1) t) := by
  have law := post_white_complement (Ld_step (x := x) (lo := e) J) (Ld_step (J + 1)) h.1 h.2
  exact ⟨fun t ht => (law t ht).1, fun t ht => (law t ht).2⟩

/-- The rest over a window is at most the sum of what its two wheels can leave. -/
theorem window_bound (x : Int → Bool) (e c : Int) {J T A B : Nat}
    (hA : ∀ (K : Int) (u l : Nat), T ≤ u + K →
      (sumTo (fun i => reading (Ld x e J) K (u + i)) l).natAbs ≤ A)
    (hB : ∀ (K : Int) (u l : Nat), T ≤ u + K →
      (sumTo (fun i => reading (Ld x e (J + 1)) K (u + i)) l).natAbs ≤ B)
    (a : Nat) (ha : 2 * T + J + (c - e).natAbs ≤ a) (n : Nat) :
    (sumTo (fun j => rest x e J c (a + j)) n).natAbs ≤ A + B := by
  have split := window_split x e c J a n (by omega) (by omega)
  simp only at split
  rw [split]
  exact Nat.le_trans (Int.natAbs_add_le _ _)
    (Nat.add_le_add (hA _ _ _ (by omega)) (hB _ _ _ (by omega)))

theorem still_bound {w : Nat → Bool} {T : Nat} {b : Bool} (hw : ∀ t, T ≤ t → w t = b)
    (K : Int) (u l : Nat) (hu : T ≤ u + K) :
    (sumTo (fun i => reading w K (u + i)) l).natAbs ≤ 1 :=
  anti_window (by omega) (fun k _ => by unfold reading; rw [signed_abs]; omega)
    (fun k hk => reading_still hw k (by omega)) l

theorem anti_bound {w : Nat → Bool} {T p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (hw : ∀ t, T ≤ t → w (t + p) = !w t) (K : Int) (u l : Nat) (hu : T ≤ u + K) :
    (sumTo (fun i => reading w K (u + i)) l).natAbs ≤ p :=
  anti_window hp (fun k _ => by unfold reading; rw [signed_abs]; omega)
    (fun k hk => reading_anti even hw k (by omega)) l

/-- Three cuts at every doubling. If wheel `J` settles to white and wheel `J + 1` then changes
colour every `p` ticks, with `p` even, the cuts at `J`, `J + 1` and `J + 2` leave at most `p + 1`,
in every column and over every later window of any length. -/
theorem doubling_window {x : Int → Bool} {e : Int} {J S p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (h : Doubles x e J S p) {i : Nat} (hi : i ≤ 2) (c : Int) (a : Nat)
    (ha : 2 * (S + p + 3) + J + (c - e).natAbs ≤ a) (n : Nat) :
    (sumTo (fun j => rest x e (J + i) c (a + j)) n).natAbs ≤ p + 1 := by
  obtain ⟨black, turn⟩ := after_doubling h
  obtain ⟨white, anti⟩ := h
  have anti' : ∀ t, S + p + 2 ≤ t → Ld x e (J + 3) (t + p) = !Ld x e (J + 3) t := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [show s + 1 + p = s + p + 1 by omega, turn _ (by omega), turn _ (by omega),
      anti _ (by omega)]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · have := window_bound x e c (T := S) (still_bound white) (anti_bound hp even anti) a (by omega) n
    simp only [Nat.add_zero]; omega
  · exact window_bound x e c (T := S + p + 2)
      (anti_bound hp even fun t ht => anti t (by omega))
      (still_bound fun t ht => black t (by omega)) a (by omega) n
  · have := window_bound x e c (J := J + 2) (T := S + p + 2)
      (still_bound fun t ht => black t (by omega)) (anti_bound hp even anti') a (by omega) n
    omega

/-- The strip between two doublings. Over every later window of every column the charge on the
wheels between a cut at one doubling and a cut at another is bounded by the two clocks alone,
however far apart the doublings are. -/
theorem strip_window {x : Int → Bool} {e : Int} {J S p K U q : Nat} (hp : 0 < p)
    (even : p % 2 = 0) (h : Doubles x e J S p) (hq : 0 < q) (even' : q % 2 = 0) (h' : Doubles x e K U q)
    {i j : Nat} (hi : i ≤ 2) (hj : j ≤ 2) (c : Int) (a : Nat)
    (ha : 2 * (S + p + 3) + J + (c - e).natAbs ≤ a) (ha' : 2 * (U + q + 3) + K + (c - e).natAbs ≤ a)
    (n : Nat) :
    2 * (sumTo (fun k =>
      eastDefect x e (J + i) c (a + k) - eastDefect x e (K + j) c (a + k)) n).natAbs ≤ p + q + 2 := by
  have one := doubling_window hp even h hi c a ha n
  have two := doubling_window hq even' h' hj c a ha' n
  have parts := sumTo_sub (fun k => rest x e (K + j) c (a + k)) (fun k => rest x e (J + i) c (a + k)) n
  rw [sumTo_congr _ (fun k => 2 * (eastDefect x e (J + i) c (a + k) - eastDefect x e (K + j) c (a + k)))
    n (fun k _ => by unfold rest; omega), sumTo_mul_left] at parts
  omega

/-- Wheel `0` is constant, and wheel `1` is constant from tick `1`. -/
theorem first_wheels {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false) :
    (∀ n t, Ld x e 0 (t + n) = Ld x e 0 t) ∧ ∀ n t, 1 ≤ t → Ld x e 1 (t + n) = Ld x e 1 t := by
  have law := Ld_recurrence west
  have fixed (n t : Nat) : Ld x e 0 (t + n) = Ld x e 0 t := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← Nat.add_assoc, law.1, ih]
  refine ⟨fixed, fun n t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, law.2.1, ih, law.2.1, show s + 1 + n = s + (1 + n) by omega, fixed]
    cases Ld x e 0 s <;> simp

/-- On a row with a leftmost black cell, some wheel never takes up a given positive clock. -/
theorem exists_unsettled {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false)
    (root : x e = true) {p : Nat} (hp : 0 < p) : ∃ j, ¬∃ T, PeriodFrom (Ld x e j) T p := by
  have law := Ld_recurrence west
  have edge : ∀ t, Ld x e 0 t = true := by
    intro t
    induction t with
    | zero => unfold Ld; simpa [evol] using root
    | succ t ih => rw [law.1, ih]
  apply Classical.byContradiction
  intro none
  have all : ∀ j, ∃ T, PeriodFrom (Ld x e j) T p := fun j =>
    Classical.byContradiction fun h => none ⟨j, h⟩
  have common : ∀ m, ∃ T, ∀ j, j ≤ m → PeriodFrom (Ld x e j) T p := by
    intro m
    induction m with
    | zero =>
      obtain ⟨T, hT⟩ := all 0
      exact ⟨T, fun j hj => by rw [show j = 0 by omega]; exact hT⟩
    | succ m ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨U, hU⟩ := all (m + 1)
      refine ⟨max T U, fun j hj => ?_⟩
      by_cases le : j ≤ m
      · exact period_mono (hT j le) (by omega)
      · rw [show j = m + 1 by omega]; exact period_mono hU (by omega)
  obtain ⟨T, hT⟩ := common (2 ^ p * 2 ^ p + 1)
  have shifted : Recurrence (fun j t => Ld x e j (t + T)) :=
    ⟨fun t => by simpa only [Nat.add_right_comm] using law.1 (t + T),
      fun t => by simpa only [Nat.add_right_comm] using law.2.1 (t + T),
      fun i t => by simpa only [Nat.add_right_comm] using law.2.2 i (t + T)⟩
  obtain ⟨j, hj, bad⟩ := Rule30RootedWhiteReturns.escapes_clock shifted (edge _) hp
  exact bad fun t _ => by simpa only [Nat.add_right_comm] using hT j hj (t + T) (by omega)

/-- If wheels `0` and `1` take up the clock `p` and wheel `j` never does, some wheel before `j` is a
doubling at `p`, and the wheel two after it never takes up `p`. -/
theorem doubling_before {x : Int → Bool} {e : Int} {p j : Nat}
    (h0 : ∃ T, PeriodFrom (Ld x e 0) T p) (h1 : ∃ T, PeriodFrom (Ld x e 1) T p)
    (hj : ¬∃ T, PeriodFrom (Ld x e j) T p) :
    ∃ k S, k + 2 ≤ j ∧ (¬∃ T, PeriodFrom (Ld x e (k + 2)) T p) ∧ Doubles x e (k + 1) S p := by
  obtain ⟨k, hk, ⟨T, per0⟩, ⟨U, per1⟩, h2⟩ :=
    Rule30LeftAntiPeriod.exists_step_break (P := fun i => ∃ T, PeriodFrom (Ld x e i) T p) h0 h1 hj
  have per0 := period_mono per0 (Nat.le_max_left T U)
  have per1 := period_mono per1 (Nat.le_max_right T U)
  have white : ∀ t, max T U ≤ t → Ld x e (k + 1) t = false := by
    intro t ht
    cases b : Ld x e (k + 1) t with
    | false => rfl
    | true => exact absurd ⟨t + 1, reset_periodic (Ld_step k) per0 per1 ht b⟩ h2
  refine ⟨k, max T U, hk, h2, white, ?_⟩
  rcases white_period_or_antiperiodic (Ld_step k) per0 white with h | h
  · exact absurd ⟨_, h⟩ h2
  · exact h

/-- Every row with a leftmost black cell has a doubling after any wheel, at an even clock. -/
theorem exists_doubling {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false)
    (root : x e = true) (N : Nat) : ∃ J S r, N ≤ J ∧ Doubles x e J S (2 ^ (r + 1)) := by
  have law := Ld_recurrence west
  let P := 2 ^ (N + 1)
  have hP : 0 < P := Nat.two_pow_pos _
  have early : ∀ j, j ≤ N + 1 → ∃ T, PeriodFrom (Ld x e j) T P := by
    intro j hj
    refine ⟨2 ^ j - 1, fun t ht => ?_⟩
    have h := period_mul
      (uniform_period law j) (2 ^ (N + 1 - j)) t ht
    rwa [← Nat.pow_add, show N + 1 - j + j = N + 1 by omega] at h
  obtain ⟨j, hj⟩ := exists_unsettled west root hP
  obtain ⟨k, S, -, h2, h⟩ := doubling_before (early 0 (by omega)) (early 1 (by omega)) hj
  refine ⟨k + 1, S, N, Nat.le_of_not_lt fun lt => h2 (early (k + 2) (by omega)), h⟩

/-- Every row with a leftmost black cell has a doubling at every positive clock. -/
theorem exists_clock {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false)
    (root : x e = true) {p : Nat} (hp : 0 < p) : ∃ J S, Doubles x e J S p := by
  obtain ⟨j, hj⟩ := exists_unsettled west root hp
  obtain ⟨fixed, first⟩ := first_wheels west
  obtain ⟨k, S, -, -, h⟩ :=
    doubling_before ⟨0, fun t _ => fixed p t⟩ ⟨1, fun t ht => first p t ht⟩ hj
  exact ⟨k + 1, S, h⟩

/-- A doubling of wheel `J` at clock `p` has settled by tick `J * p`. Run backwards, the recurrence
gives every wheel up to `J` the period `p`; run forwards, each of them takes it up within `p` ticks
of the one before. -/
theorem doubling_early {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false) {J S p : Nat}
    (hp : 0 < p) (h : Doubles x e J S p) : 0 < J ∧ Doubles x e J (J * p) p := by
  obtain ⟨white, anti⟩ := h
  have law := Ld_recurrence west
  obtain ⟨fixed, first⟩ := first_wheels west
  match J with
  | 0 =>
    have a := anti (S + 1) (by omega)
    rw [first p _ (by omega)] at a
    cases b : Ld x e 1 (S + 1) <;> simp [b] at a
  | k + 1 =>
    have per : PeriodFrom (Ld x e (k + 1)) S p := fun t ht => by
      rw [white _ (by omega), white t ht]
    have before : PeriodFrom (Ld x e k) S p := by
      have back (t : Nat) (ht : S ≤ t) :
          Ld x e k t = xor (Ld x e (k + 2) (t + 1)) (Ld x e (k + 2) t) := by
        rw [law.2.2, white t ht]; cases Ld x e k t <;> cases Ld x e (k + 2) t <;> rfl
      intro t ht
      rw [back _ (by omega), back t ht, show t + p + 1 = t + 1 + p by omega, anti _ (by omega),
        anti t ht]
      cases Ld x e (k + 2) (t + 1) <;> cases Ld x e (k + 2) t <;> rfl
    have all := per_down_all law.2.2 before per
    have settled (m : Nat) (hm : m ≤ k) :
        Rule30ClockReach.Prefix (Ld x e) (m + 1) ((m + 1) * p) p := by
      induction m with
      | zero =>
        intro i hi t ht
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact fixed p t
        · exact first p t (by omega)
      | succ m ih =>
        rw [Nat.succ_mul (m + 1)]
        exact Rule30ClockReach.periodStep law (by omega) hp (ih (by omega)) ⟨S, all _ (by omega)⟩
    have early := settled k (Nat.le_refl k)
    have still (t : Nat) (ht : (k + 1) * p ≤ t) : Ld x e (k + 1) t = false := by
      have := Nat.le_mul_of_pos_right S hp
      rw [← period_mul (early _ (Nat.le_refl _)) S t ht]; exact white _ (by omega)
    refine ⟨by omega, still, ?_⟩
    rcases white_period_or_antiperiodic (law.2.2 k) (early k (by omega)) still with h | h
    · have a := anti (S + (k + 1) * p) (by omega)
      rw [h _ (by omega)] at a
      cases b : Ld x e (k + 2) (S + (k + 1) * p) <;> simp [b] at a
    · exact h

/-! ### Column densities -/

theorem black_total (f : Nat → Bool) (n : Nat) :
    2 * (blackCountFor f n : Int) - n = sumTo (fun t => spinValP2 (f t)) n := by
  have flip : sumTo (fun t => spinValP2 (f t)) n = sumTo (fun t => (-1) * z f t) n :=
    sumTo_congr _ _ _ fun i _ => by unfold z sign spinValP2; cases f i <;> decide
  have count : sumTo (z f) n = n - 2 * (ones f n : Int) := signedSum_eq f n
  rw [flip, sumTo_mul_left, count, blackCountFor_eq_ones]; omega

theorem rest_total (x : Int → Bool) (e : Int) (J : Nat) (c : Int) (n : Nat) :
    sumTo (rest x e J c) n =
      2 * (blackCountFor (fun t => evol x t c) n : Int) - n - 2 * eastCharge x e J c n := by
  rw [black_total, eastCharge, ← sumTo_mul_left 2, ← sumTo_sub]; rfl

/-- Two sequences differing by a sublinear one, up to a factor two, are sublinear together. -/
theorem sublinear_iff {f g r : Nat → Int} (h : ∀ n, r n = f n - 2 * g n) (hr : Sublinear r) :
    Sublinear f ↔ Sublinear g := by
  constructor
  · intro hf k hk
    obtain ⟨A, hA⟩ := hf k hk
    obtain ⟨B, hB⟩ := hr k hk
    refine ⟨max A B, fun n hn => ?_⟩
    have a := hA n (by omega)
    have b := hB n (by omega)
    have le : 2 * (g n).natAbs ≤ (f n).natAbs + (r n).natAbs := by have := h n; omega
    have := Nat.mul_le_mul_left k le
    rw [Nat.mul_add, Nat.mul_left_comm] at this
    omega
  · intro hg k hk
    obtain ⟨A, hA⟩ := hg (4 * k) (by omega)
    obtain ⟨B, hB⟩ := hr (2 * k) (by omega)
    refine ⟨max A B, fun n hn => ?_⟩
    have a := hA n (by omega)
    have b := hB n (by omega)
    have le : (f n).natAbs ≤ 2 * (g n).natAbs + (r n).natAbs := by have := h n; omega
    have := Nat.mul_le_mul_left k le
    rw [Nat.mul_add, Nat.mul_left_comm] at this
    rw [Nat.mul_assoc] at a b
    omega

/-- What a doubling leaves of a column's balance from tick zero on. The bound uses only the date `S`
and clock `p` of the doubling, its wheel `J` and the distance of the column from the edge. -/
theorem doubling_total {x : Int → Bool} {e : Int} {J S p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (h : Doubles x e J S p) {i : Nat} (hi : i ≤ 2) (c : Int) (n : Nat) :
    (2 * (blackCountFor (fun t => evol x t c) n : Int) - n - 2 * eastCharge x e (J + i) c n).natAbs ≤
      2 * S + 3 * p + J + 7 + (c - e).natAbs + (c - e).natAbs * (2 * (c - e).natAbs) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (S + p + 3) + J + (c - e).natAbs := ⟨_, rfl⟩
  have early (m : Nat) := Nat.le_trans (rest_prefix x e c (J + i) m) (Nat.add_le_add_left
    (Nat.mul_le_mul_right (2 * (c - e).natAbs) (Nat.min_le_right m (c - e).natAbs)) m)
  rw [← rest_total]
  by_cases le : n ≤ a
  · have := early n; omega
  · have first := early a
    have later := doubling_window hp even h hi c a (by omega) (n - a)
    have parts := sumTo_add (rest x e (J + i) c) a (n - a)
    rw [show a + (n - a) = n by omega] at parts
    omega

/-- Balance lives beyond the cuts. Along any choice of doublings, fixed or changing with `n`, whose
date, clock and wheel are together `o(n)`, a column has density one half exactly when its charge on
the wheels after the cut is `o(n)`. -/
theorem balance_along {x : Int → Bool} {e : Int} {J S p : Nat → Nat}
    (clock : ∀ n, 0 < p n ∧ p n % 2 = 0) (h : ∀ n, Doubles x e (J n) (S n) (p n))
    (slow : Sublinear fun n => ((S n + p n + J n : Nat) : Int)) {i : Nat} (hi : i ≤ 2) (c : Int) :
    HalfDensity (fun t => evol x t c) ↔ Sublinear fun n => eastCharge x e (J n + i) c n := by
  refine sublinear_iff (fun n => rfl) fun k hk => ?_
  obtain ⟨M, hM⟩ : ∃ M, M = 7 + (c - e).natAbs + (c - e).natAbs * (2 * (c - e).natAbs) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := slow (6 * k) (by omega)
  refine ⟨max N (2 * (k * M)), fun n hn => ?_⟩
  have s := hN n (by omega)
  have t := Nat.mul_le_mul_left k (doubling_total (clock n).1 (clock n).2 (h n) hi c n)
  have u : k * (2 * S n + 3 * p n + J n + 7 + (c - e).natAbs + (c - e).natAbs * (2 * (c - e).natAbs)) ≤
      k * (3 * (S n + p n + J n) + M) := Nat.mul_le_mul_left k (by omega)
  rw [Int.natAbs_natCast, Nat.mul_assoc, show 6 * (k * (S n + p n + J n)) =
    2 * (k * (3 * (S n + p n + J n))) by rw [Nat.mul_left_comm k 3]; omega] at s
  have v : k * (3 * (S n + p n + J n) + M) = k * (3 * (S n + p n + J n)) + k * M := Nat.mul_add _ _ _
  have w : 2 * (k * M) ≤ n := by omega
  exact (by omega : ∀ {a b c d m : Nat}, a ≤ b → b ≤ c → c = d + m → 2 * d ≤ n → 2 * m ≤ n → a ≤ n)
    t u v s w

/-- The dates of `doubling_early` make `J n * p n = o(n)` enough, on every row that is white to the
left of the site the wheels are counted from. -/
theorem balance_slow {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false) {J p : Nat → Nat}
    (clock : ∀ n, 0 < p n ∧ p n % 2 = 0) (h : ∀ n, ∃ S, Doubles x e (J n) S (p n))
    (slow : Sublinear fun n => ((J n * p n : Nat) : Int)) {i : Nat} (hi : i ≤ 2) (c : Int) :
    HalfDensity (fun t => evol x t c) ↔ Sublinear fun n => eastCharge x e (J n + i) c n := by
  have early (n : Nat) := (h n).elim fun _ d => doubling_early west (clock n).1 d
  refine balance_along clock (fun n => (early n).2) (fun k hk => ?_) hi c
  obtain ⟨N, hN⟩ := slow (3 * k) (by omega)
  refine ⟨N, fun n hn => ?_⟩
  have s := hN n hn
  have wheel := Nat.le_mul_of_pos_right (J n) (clock n).1
  have tick := Nat.le_mul_of_pos_left (p n) (early n).1
  have t : k * (J n * p n + p n + J n) ≤ k * (3 * (J n * p n)) := Nat.mul_le_mul_left k (by omega)
  rw [Int.natAbs_natCast, Nat.mul_assoc, ← Nat.mul_left_comm] at s
  rw [Int.natAbs_natCast]
  exact Nat.le_trans t s

/-! ### Periodic weights -/

/-- The ray from tick `t` of column `c` lands on wheel `J` when `t + (c - e) - J` is even and on
wheel `J + 1` when it is odd. -/
theorem rest_landing (x : Int → Bool) (e c : Int) {J t i : Nat} (h : J + (c - e).natAbs ≤ t)
    (phase : ((t : Int) + (c - e) - J) % 2 = i) :
    rest x e J c t =
      altSignP2 (steps (c - e) J t) * spinValP2 (Ld x e (J + i) (t - steps (c - e) J t)) := by
  rw [rest_eq x e c J t (by omega)]
  congr 2
  unfold Ld steps
  congr 1
  omega

/-- A wheel that has settled to one colour freezes the rest on its landings: on one class of ticks
modulo four the rest is that colour, and on the other class of the same parity its opposite. -/
theorem rest_frozen {x : Int → Bool} {e c : Int} {J S i t : Nat} {b : Bool} (hi : i ≤ 1)
    (still : ∀ u, S ≤ u → Ld x e (J + i) u = b) (ht : 2 * S + J + (c - e).natAbs ≤ t) :
    (((t : Int) + (c - e) - J) % 4 = i → rest x e J c t = spinValP2 b) ∧
      (((t : Int) + (c - e) - J) % 4 = i + 2 → rest x e J c t = -spinValP2 b) := by
  have late : S ≤ t - steps (c - e) J t := by unfold steps; omega
  constructor
  · intro h
    rw [rest_landing x e c (i := i) (by omega) (by omega), still _ late,
      altSignP2_even (by unfold steps; omega), Int.one_mul]
  · intro h
    rw [rest_landing x e c (i := i) (by omega) (by omega), still _ late,
      Rule30AntitheticGreenAndTauberian.altSignP2_odd (by unfold steps; omega), Int.neg_one_mul]

/-- The weighted rests on the landings on one settled wheel. If the weight is at most `B` in size
and has a period `T` with `T % 4 = 2`, they sum to at most `T * B` over every later window when the
wheel keeps one colour, and to at most `T * p * B` when it changes colour every `p` ticks, `p` even. -/
theorem landing_window {x : Int → Bool} {e c : Int} {J S i p T B : Nat} {χ : Nat → Int}
    (bound : ∀ t, (χ t).natAbs ≤ B) (per : ∀ t, χ (t + T) = χ t) (two : T % 4 = 2)
    (a : Nat) (ha : 2 * S + J + (c - e).natAbs ≤ a) (n : Nat) :
    ((∃ b, ∀ u, S ≤ u → Ld x e (J + i) u = b) →
      (sumTo (fun k => if ((a + k : Nat) + (c - e) - J : Int) % 2 = i then
        χ (a + k) * rest x e J c (a + k) else 0) n).natAbs ≤ T * B) ∧
    (0 < p → p % 2 = 0 → (∀ u, S ≤ u → Ld x e (J + i) (u + p) = !Ld x e (J + i) u) →
      (sumTo (fun k => if ((a + k : Nat) + (c - e) - J : Int) % 2 = i then
        χ (a + k) * rest x e J c (a + k) else 0) n).natAbs ≤ T * p * B) := by
  let f (t : Nat) : Int := if ((t : Int) + (c - e) - J) % 2 = i then χ t * rest x e J c t else 0
  have small (t : Nat) (ht : a ≤ t) : (f t).natAbs ≤ B := by
    simp only [f]; split
    · rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul (bound t) (rest_abs x e c J t (by omega))) (by omega)
    · simp
  have moved (k : Nat) (hk : k % 2 = 0) (t : Nat) (ht : a ≤ t) :
      steps (c - e) J (t + k) = steps (c - e) J t + k / 2 ∧
        t + k - steps (c - e) J (t + k) = t - steps (c - e) J t + k / 2 ∧
        (((t + k : Nat) : Int) + (c - e) - J) % 2 = ((t : Int) + (c - e) - J) % 2 := by
    unfold steps; omega
  have cycle (k t : Nat) : χ (t + T * k) = χ t := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
  have late (t : Nat) (ht : a ≤ t) : S ≤ t - steps (c - e) J t := by unfold steps; omega
  constructor
  · rintro ⟨b, still⟩
    refine anti_window_le (h := f) (by omega) small (fun t ht => ?_) n
    obtain ⟨s1, s2, s3⟩ := moved T (by omega) t ht
    simp only [f]
    rw [s3]
    split
    · rename_i phase
      rw [per, rest_landing x e c (by omega) (by rw [s3]; exact phase), s2, s1,
        still _ (by have := late t ht; omega), rest_landing x e c (by omega) phase,
        still _ (late t ht), altSignP2_add,
        Rule30AntitheticGreenAndTauberian.altSignP2_odd (m := T / 2) (by omega)]
      simp only [Int.mul_neg, Int.mul_one, Int.neg_mul]
    · simp
  · intro hp even anti
    have even2 : (T * p) % 2 = 0 := by rw [Nat.mul_mod, even, Nat.mul_zero]
    have half : T * p / 2 = (2 * (T / 4) + 1) * p := by
      obtain ⟨r, hr⟩ : ∃ r, T = 4 * r + 2 := ⟨T / 4, by omega⟩
      subst hr
      rw [show (4 * r + 2) * p = 2 * ((2 * r + 1) * p) by rw [← Nat.mul_assoc]; congr 1; omega,
        Nat.mul_div_cancel_left _ (by omega)]
      congr 2; omega
    refine anti_window_le (h := f) (Nat.mul_pos (by omega) hp) small (fun t ht => ?_) n
    obtain ⟨s1, s2, s3⟩ := moved (T * p) even2 t ht
    simp only [f]
    rw [s3]
    split
    · rename_i phase
      rw [cycle, rest_landing x e c (by omega) (by rw [s3]; exact phase), s2, s1, half,
        Rule30LeftAntiPeriod.apply_add_odd_mul_of_antiperiodic anti (late t ht),
        rest_landing x e c (by omega) phase, altSignP2_add,
        altSignP2_even (m := (2 * (T / 4) + 1) * p) (by rw [Nat.mul_mod, even, Nat.mul_zero])]
      cases Ld x e (J + i) (t - steps (c - e) J t) <;>
        simp only [spinValP2, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true,
          ite_false, Int.mul_neg, Int.neg_neg, Int.mul_one]
    · simp

/-- A weight with a period not divisible by four also has a period `T` with `T % 4 = 2`, at most
twice as long. -/
theorem period_two_mod_four {χ : Nat → Int} {M : Nat} (per : ∀ t, χ (t + M) = χ t)
    (four : M % 4 ≠ 0) : ∃ T, T % 4 = 2 ∧ T ≤ 2 * M ∧ ∀ t, χ (t + T) = χ t := by
  by_cases odd : M % 2 = 1
  · exact ⟨2 * M, by omega, by omega, fun t => by rw [show t + 2 * M = t + M + M by omega, per, per]⟩
  · exact ⟨M, by omega, by omega, per⟩

/-- Periodic weights at a doubling. Let a weight be at most `B` in size, with a period `M` not
divisible by four. Then the cuts at `J`, `J + 1` and `J + 2` of a doubling with an even clock `p`
leave at most `2 * M * (p + 1) * B` of the weighted rests over every later window of every column.
For the weight `(-1) ^ t` this is the alternating balance. -/
theorem weighted_window {x : Int → Bool} {e : Int} {J S p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (h : Doubles x e J S p) {i : Nat} (hi : i ≤ 2) (c : Int) {χ : Nat → Int} {M B : Nat}
    (per : ∀ t, χ (t + M) = χ t) (four : M % 4 ≠ 0) (bound : ∀ t, (χ t).natAbs ≤ B) (a : Nat)
    (ha : 2 * (S + p + 3) + J + (c - e).natAbs ≤ a) (n : Nat) :
    (sumTo (fun k => χ (a + k) * rest x e (J + i) c (a + k)) n).natAbs ≤ 2 * M * (p + 1) * B := by
  obtain ⟨T, two, short, perT⟩ := period_two_mod_four per four
  obtain ⟨black, turn⟩ := after_doubling h
  obtain ⟨white, anti⟩ := h
  have anti' : ∀ t, S + p + 2 ≤ t → Ld x e (J + 3) (t + p) = !Ld x e (J + 3) t := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [show s + 1 + p = s + p + 1 by omega, turn _ (by omega), turn _ (by omega),
      anti _ (by omega)]
  let f (j : Nat) (k : Nat) : Int :=
    if ((a + k : Nat) + (c - e) - (J + i : Nat) : Int) % 2 = j then
      χ (a + k) * rest x e (J + i) c (a + k) else 0
  have split (k : Nat) : χ (a + k) * rest x e (J + i) c (a + k) = f 0 k + f 1 k := by
    simp only [f]; split <;> split <;> omega
  have sum (m : Nat) : sumTo (fun k => f 0 k + f 1 k) m = sumTo (f 0) m + sumTo (f 1) m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Rule30P2Bridge.sumTo_succ, ih]; omega
  rw [sumTo_congr _ _ _ fun k _ => split k, sum]
  have tri := Int.natAbs_add_le (sumTo (f 0) n) (sumTo (f 1) n)
  have total : T * B + T * p * B ≤ 2 * M * (p + 1) * B := by
    have e1 : T * B + T * p * B = T * (p + 1) * B := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]; omega
    rw [e1]; exact Nat.mul_le_mul_right B (Nat.mul_le_mul_right (p + 1) short)
  have win (j S' : Nat) (hS : 2 * S' + (J + i) + (c - e).natAbs ≤ a) :=
    landing_window (x := x) (e := e) (c := c) (J := J + i) (S := S') (i := j) (p := p) bound perT
      two a hS n
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · have w0 := (win 0 S (by omega)).1 ⟨false, white⟩
    have w1 := (win 1 S (by omega)).2 hp even anti
    simp only [f, Nat.add_zero] at w0 w1 ⊢
    omega
  · have w0 := (win 0 S (by omega)).2 hp even anti
    have w1 := (win 1 (S + p + 1) (by omega)).1 ⟨true, fun u hu => black u hu⟩
    simp only [f] at w0 w1 ⊢
    omega
  · have w0 := (win 0 (S + p + 1) (by omega)).1 ⟨true, fun u hu => black u hu⟩
    have w1 := (win 1 (S + p + 2) (by omega)).2 hp even anti'
    simp only [f] at w0 w1 ⊢
    omega

/-- So for every weight with a period not divisible by four, at each of the three cuts of a doubling
with an even clock, the weighted balance of a column is `o(n)` exactly when the weighted charge
after the cut is. -/
theorem weighted_balance_iff {x : Int → Bool} {e : Int} {J S p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (h : Doubles x e J S p) {i : Nat} (hi : i ≤ 2) (c : Int) {χ : Nat → Int} {M : Nat}
    (per : ∀ t, χ (t + M) = χ t) (four : M % 4 ≠ 0) :
    Sublinear (sumTo fun t => χ t * spinValP2 (evol x t c)) ↔
      Sublinear (sumTo fun t => χ t * eastDefect x e (J + i) c t) := by
  obtain ⟨B, bound⟩ : ∃ B, ∀ t, (χ t).natAbs ≤ B := by
    have first : ∀ m, ∃ B, ∀ t, t < m → (χ t).natAbs ≤ B := by
      intro m
      induction m with
      | zero => exact ⟨0, fun t ht => absurd ht (by omega)⟩
      | succ m ih =>
        obtain ⟨B, hB⟩ := ih
        refine ⟨max B (χ m).natAbs, fun t ht => ?_⟩
        by_cases lt : t < m
        · exact Nat.le_trans (hB t lt) (Nat.le_max_left _ _)
        · rw [show t = m by omega]; exact Nat.le_max_right _ _
    obtain ⟨B, hB⟩ := first M
    refine ⟨B, fun t => ?_⟩
    have back (r k : Nat) : χ (r + M * k) = χ r := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
    rw [← Nat.mod_add_div t M, back]
    exact hB _ (Nat.mod_lt _ (by omega))
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (S + p + 3) + J + (c - e).natAbs := ⟨_, rfl⟩
  apply sublinear_iff (r := sumTo fun t => χ t * rest x e (J + i) c t)
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have one : χ n * rest x e (J + i) c n =
          χ n * spinValP2 (evol x n c) - 2 * (χ n * eastDefect x e (J + i) c n) := by
        unfold rest; rw [Int.mul_sub, Int.mul_left_comm]
      simp only [Rule30P2Bridge.sumTo_succ]; rw [ih, one]; omega
  · intro k hk
    obtain ⟨C, hC⟩ : ∃ C, C = (sumTo (fun t => χ t * rest x e (J + i) c t) a).natAbs +
        2 * M * (p + 1) * B := ⟨_, rfl⟩
    refine ⟨max a (k * C), fun n hn => ?_⟩
    have parts := sumTo_add (fun t => χ t * rest x e (J + i) c t) a (n - a)
    rw [show a + (n - a) = n by omega] at parts
    have later := weighted_window hp even h hi c per four bound a (by omega) (n - a)
    have le : (sumTo (fun t => χ t * rest x e (J + i) c t) n).natAbs ≤ C := by
      rw [parts]; exact Nat.le_trans (Int.natAbs_add_le _ _) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left k le) (by omega)

/-! ### Periods of a column -/

/-- Periods live beyond the cut too. If wheels `J` and `J + 1` repeat every `P` ticks, `P` even, a
column has a period divisible by `2 * P` from a late tick on exactly when its count on the wheels
after `J`, read tick by tick, has that period from the same tick on. -/
theorem period_beyond (x : Int → Bool) (e c : Int) {J S P : Nat} (even : P % 2 = 0)
    (h0 : PeriodFrom (Ld x e J) S P) (h1 : PeriodFrom (Ld x e (J + 1)) S P) (k T : Nat)
    (hT : 2 * S + J + (c - e).natAbs ≤ T) :
    (∀ t, T ≤ t → evol x (t + 2 * P * k) c = evol x t c) ↔
      ∀ t, T ≤ t → eastDefect x e J c (t + 2 * P * k) = eastDefect x e J c t := by
  have same (t : Nat) (ht : T ≤ t) : rest x e J c (t + 2 * P * k) = rest x e J c t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, rest_period x e c even h0 h1 _ (by omega), ih]
  constructor
  · intro h t ht
    have := same t ht
    unfold rest at this; rw [h t ht] at this; omega
  · intro h t ht
    have := same t ht
    unfold rest at this; rw [h t ht] at this
    cases a : evol x (t + 2 * P * k) c <;> cases b : evol x t c <;> simp [a, b, spinValP2] at this ⊢ <;>
      omega

/-- On a row that is white to the left of `e`, and after every wheel `J`, a column is eventually
periodic exactly when its tick-by-tick count on the wheels after `J` is. -/
theorem periodic_iff_beyond {x : Int → Bool} {e : Int} (west : ∀ p, p < e → x p = false) (J : Nat)
    (c : Int) : EventuallyPeriodic (fun t => evol x t c) ↔
      ∃ T p, 0 < p ∧ ∀ t, T ≤ t → eastDefect x e J c (t + p) = eastDefect x e J c t := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (J + 1) := ⟨_, rfl⟩
  have law := Ld_recurrence west
  have half : 2 ^ (J + 1) = 2 ^ J * 2 := Nat.pow_succ 2 J
  have pos := Nat.two_pow_pos J
  have h1 : PeriodFrom (Ld x e (J + 1)) P P := by
    rw [hP]; exact period_mono (uniform_period law (J + 1)) (by omega)
  have h0 : PeriodFrom (Ld x e J) P P := fun t ht => by
    have := period_mul (uniform_period law J) 2 t (by omega)
    rwa [show 2 * 2 ^ J = P by omega] at this
  have many {α : Type} {g : Nat → α} {T p : Nat} (h : ∀ t, T ≤ t → g (t + p) = g t) (m t : Nat)
      (ht : T ≤ t) : g (t + m * p) = g t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]
  constructor
  · rintro ⟨T, p, hp, h⟩
    refine ⟨max T (2 * P + J + (c - e).natAbs), 2 * P * p, Nat.mul_pos (by omega) hp, ?_⟩
    exact (period_beyond x e c (by omega) h0 h1 p _ (by omega)).mp fun t ht =>
      many (g := fun t => evol x t c) h (2 * P) t (by omega)
  · rintro ⟨T, p, hp, h⟩
    refine ⟨max T (2 * P + J + (c - e).natAbs), 2 * P * p, Nat.mul_pos (by omega) hp, ?_⟩
    exact (period_beyond x e c (by omega) h0 h1 p _ (by omega)).mpr fun t ht =>
      many h (2 * P) t (by omega)

/-! ### Problems 1 and 2 -/

theorem seed_west (p : Int) (h : p < 0) : seed p = false := by simp [seed]; omega

theorem center_eq : (fun t => evol seed t 0) = center := funext fun t => evol_seed t 0

/-- Problem 1 beyond any wheel. For every `J`, the centre column of the single seed is eventually
periodic exactly when its tick-by-tick count on the wheels after `J` is. -/
theorem problem1_iff_beyond (J : Nat) :
    Problem1 ↔
      ¬ ∃ T p, 0 < p ∧ ∀ t, T ≤ t → eastDefect seed 0 J 0 (t + p) = eastDefect seed 0 J 0 t := by
  rw [← periodic_iff_beyond seed_west J 0, center_eq]; rfl

/-- Problem 2 beyond the settled edge. For the wheels of the single seed and any choice of doublings
`J n` at clocks `p n` with `J n * p n = o(n)`, Problem 2 is the statement that the centre's charge
after the cut is `o(n)`. A constant `J` is allowed, and `exists_doubling` gives doublings beyond any
wheel. -/
theorem problem2_iff_beyond {J p : Nat → Nat} (clock : ∀ n, 0 < p n ∧ p n % 2 = 0)
    (h : ∀ n, ∃ S, Doubles seed 0 (J n) S (p n))
    (slow : Sublinear fun n => ((J n * p n : Nat) : Int)) {i : Nat} (hi : i ≤ 2) :
    Problem2 ↔ Sublinear fun n => eastCharge seed 0 (J n + i) 0 n := by
  rw [← halfDensity_center_iff, ← center_eq]
  exact balance_slow seed_west clock h slow hi 0

end Ruliology.CellularAutomata.Rule30WesternCut
