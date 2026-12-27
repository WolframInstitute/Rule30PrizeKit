module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30CoincidentForks

/-!
# Chiral station screening, black-tick fiber doubling, and odd-black metallic-ratio capacity

Elementary Boolean gate laws for arbitrary locally Rule 30 spacetime histories
(`Rule30CoincidentForks.IsR30`) and the finite driven eastern tape model
(`Rule30Realization.ycol`).

- Monotone station screening (`monotone_station_screening`): any non-decreasing station path
  `station : Nat → Int` determines the region `x > station s` from the station values
  and the initial cells strictly east of `station 0`.
- Odd-black eastern reset (`odd_black_east_reset`): using two consecutive local updates to
  preserve a white cell at column `p + 1` across every pair of black ticks at column `p`, any
  center block `0^a 1^(2 * m + 1)` starting at time `t0` resets an initially black cell at
  `p + 1` to white at `t0 + a + 2 * m + 1`.
- Finite driven-east black-tick fiber doubling and image correspondence
  (`black_tick_fiber_doubling_and_image`): across a black clock tick `clock h = true`,
  extending all length-`h` eastern tapes by one bit appends the forced bit `!(clock (h + 1))`
  to every length-`h` column-`-1` trace, doubles every fiber multiplicity, and gives the exact
  horizon-`(h + 1)` image.
- Metallic-ratio trace cover and cardinality bounds
  (`odd_black_metallic_trace_cover_and_bound`): for every `a`, `m`, and `k`, the explicit
  finite cover `metallicCover a m false k` has exact length `metallicCount a k` solving
  `u 0 = 1`, `u 1 = a + 1`, `u (k + 2) = a * u (k + 1) + u k`, contains every `k`-period
  column-`(p - 1)` trace alongside `(0^a 1^(2 * m + 1))^∞` in any `IsR30` history, and bounds
  every duplicate-free list of realized or `drivenObserved` traces by `metallicCount a k`.
  The case `a = 1, m = 0` (`01`) recovers the golden-mean restriction underlying
  `Rule30PeriodTwo.golden`. For `a = 1, m = 1`, with the clock fixed through the first
  tick after `(0111)^k`, the Fibonacci bound `metallicCount 1 k` improves on the
  `2 ^ k` count from the one-column relaxation in `Rule30OneColumnCapacity` for `k ≥ 2`.

These constraints apply to arbitrary locally valid histories and driven right halves; they do
not exclude any period of the single-seed center column, and Rule 30 Prize Problem 1 remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OddBlackMetallicCapacity

open Rule30Jen (rule)
open Rule30Realization (evol rh conf evol_conf)
open Rule30CoincidentForks (IsR30)

/-! ### Monotone station screening and odd-black eastern reset -/

/-- Two histories that agree along a non-decreasing station path and initially strictly east
of it agree strictly east of the path at every time. Examples include a fixed column
`station s = p` and a slope-`+1` ray `station s = p + s`. -/
theorem monotone_station_screening {X Y : Nat → Int → Bool}
    (hx : IsR30 X) (hy : IsR30 Y) {station : Nat → Int}
    (hmove : ∀ s, station s ≤ station (s + 1))
    (htape : ∀ s, X s (station s) = Y s (station s))
    (heast : ∀ x, station 0 < x → X 0 x = Y 0 x) :
    ∀ s x, station s < x → X s x = Y s x := by
  intro s
  induction s with
  | zero => exact heast
  | succ s ih =>
    intro x hahead
    have hstep := hmove s
    have hleft : X s (x - 1) = Y s (x - 1) := by
      by_cases hat : x - 1 = station s
      · simpa only [hat] using htape s
      · exact ih (x - 1) (by omega)
    rw [hx s x, hy s x]
    simp only [rule, hleft, ih x (by omega), ih (x + 1) (by omega)]

private theorem black_tick_lock {X : Nat → Int → Bool} (hx : IsR30 X)
    {s : Nat} {x : Int} (hblack : X s x = true) :
    X s (x - 1) = !(X (s + 1) x) := by
  have hstep := hx s x
  rw [hblack] at hstep
  cases h : X s (x - 1) <;> simp_all [rule]

private theorem black_pair_east_white {X : Nat → Int → Bool} (hx : IsR30 X)
    {s : Nat} {p : Int}
    (hc0 : X s p = true) (hc1 : X (s + 1) p = true) (hw : X s (p + 1) = false) :
    X (s + 2) (p + 1) = false := by
  have h1 : X (s + 1) (p + 1) = rule (X s p) (X s (p + 1)) (X s (p + 2)) := by
    simpa [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega] using hx s (p + 1)
  have h2 : X (s + 1) (p + 2) = rule (X s (p + 1)) (X s (p + 2)) (X s (p + 3)) := by
    simpa [show p + 2 - 1 = p + 1 by omega, show p + 2 + 1 = p + 3 by omega] using hx s (p + 2)
  have h3 : X (s + 2) (p + 1) = rule (X (s + 1) p) (X (s + 1) (p + 1)) (X (s + 1) (p + 2)) := by
    simpa [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega] using hx (s + 1) (p + 1)
  cases hright : X s (p + 2)
  · have hb : X (s + 1) (p + 1) = true := by simpa [rule, hc0, hw, hright] using h1
    simpa [rule, hc1, hb] using h3
  · have hw1 : X (s + 1) (p + 1) = false := by simpa [rule, hc0, hw, hright] using h1
    have hr1 : X (s + 1) (p + 2) = true := by simpa [rule, hw, hright] using h2
    simpa [rule, hc1, hw1, hr1] using h3

/-- Across any center block of `a` white ticks followed by `2 * m + 1` black ticks at column `p`
starting at time `t0`, an initially black cell at `p + 1` resets to white at the first tick
after the block. -/
theorem odd_black_east_reset {X : Nat → Int → Bool} (hx : IsR30 X)
    {t0 a m : Nat} {p : Int}
    (hwhite : ∀ s < a, X (t0 + s) p = false)
    (hblack : ∀ s, a ≤ s → s < a + 2 * m + 1 → X (t0 + s) p = true)
    (hinit : X t0 (p + 1) = true) :
    X (t0 + a + 2 * m + 1) (p + 1) = false := by
  have hthrough : ∀ j ≤ a, X (t0 + j) (p + 1) = true := by
    intro j
    induction j with
    | zero => intro _; simpa using hinit
    | succ j ih =>
      intro hle
      have hupd := hx (t0 + j) (p + 1)
      have hstep : X (t0 + (j + 1)) (p + 1) =
          rule (X (t0 + j) p) (X (t0 + j) (p + 1)) (X (t0 + j) (p + 2)) := by
        simpa [show t0 + j + 1 = t0 + (j + 1) by omega,
          show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega] using hupd
      simpa [rule, hwhite j (by omega), ih (by omega)] using hstep
  have hfirst : X (t0 + a + 1) (p + 1) = false := by
    have hupd := hx (t0 + a) (p + 1)
    have hstep : X (t0 + a + 1) (p + 1) =
        rule (X (t0 + a) p) (X (t0 + a) (p + 1)) (X (t0 + a) (p + 2)) := by
      simpa [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega] using hupd
    simpa [rule, hblack a (Nat.le_refl a) (by omega), hthrough a (Nat.le_refl a)] using hstep
  have hpairs : ∀ k ≤ m, X (t0 + a + 1 + 2 * k) (p + 1) = false := by
    intro k
    induction k with
    | zero => intro _; simpa using hfirst
    | succ k ih =>
      intro hle
      have hc0 : X (t0 + a + 1 + 2 * k) p = true := by
        simpa [show t0 + (a + 1 + 2 * k) = t0 + a + 1 + 2 * k by omega] using
          hblack (a + 1 + 2 * k) (by omega) (by omega)
      have hc1 : X (t0 + a + 1 + 2 * k + 1) p = true := by
        simpa [show t0 + (a + 2 + 2 * k) = t0 + a + 1 + 2 * k + 1 by omega] using
          hblack (a + 2 + 2 * k) (by omega) (by omega)
      have hpair := black_pair_east_white hx hc0 hc1 (ih (by omega))
      rwa [show t0 + a + 1 + 2 * k + 2 = t0 + a + 1 + 2 * (k + 1) by omega] at hpair
  rw [show t0 + a + 2 * m + 1 = t0 + a + 1 + 2 * m by omega]
  exact hpairs m (Nat.le_refl m)

/-! ### Finite driven eastern tapes and black-tick fiber doubling -/

/-- Embed a finite eastern bit list onto integer columns `p ≥ 1`, padded with white cells
outside the list. -/
def rightTape (seed : List Bool) (p : Int) : Bool :=
  if 1 ≤ p then seed[(p - 1).toNat]?.getD false else false

/-- Length-`h` trace of column `-1` driven by `clock` at column `0` and initial eastern tape
`seed`, computed via `Rule30Realization.ycol`. -/
def drivenWestTrace (clock : Nat → Bool) (h : Nat) (seed : List Bool) : List Bool :=
  (List.range h).map (Rule30Realization.ycol (rightTape seed) clock)

/-- All `2 ^ h` finite eastern tapes of length `h`, ordered by right-end bit extension. -/
def eastTapes : Nat → List (List Bool)
  | 0 => [[]]
  | h + 1 => (eastTapes h).flatMap (fun tape => [tape ++ [false], tape ++ [true]])

/-- List of length-`h` western column-`-1` traces produced across all `2 ^ h` eastern tapes. -/
def drivenObserved (clock : Nat → Bool) (h : Nat) : List (List Bool) :=
  (eastTapes h).map (drivenWestTrace clock h)

private theorem tape_length_of_mem {h : Nat} {seed : List Bool} (hmem : seed ∈ eastTapes h) :
    seed.length = h := by
  induction h generalizing seed with
  | zero => simpa [eastTapes] using hmem
  | succ h ih =>
    obtain ⟨old, hold, hext⟩ := List.mem_flatMap.mp hmem
    have hlen := ih hold
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hext
    rcases hext with rfl | rfl <;> simp [hlen]

private theorem rh_rightTape_append (clock : Nat → Bool) (seed : List Bool) (bit : Bool) :
    ∀ (t : Nat) (p : Int), 1 ≤ p → t + (p - 1).toNat < seed.length →
      rh (rightTape (seed ++ [bit])) clock t p = rh (rightTape seed) clock t p
  | 0, p, hp, hfit => by
    simp only [rh, rightTape, hp, ite_true]
    rw [List.getElem?_append_left (by omega : (p - 1).toNat < seed.length)]
  | t + 1, p, hp, hfit => by
    simp only [rh]
    have hcur := rh_rightTape_append clock seed bit t p hp (by omega)
    have hr := rh_rightTape_append clock seed bit t (p + 1) (by omega) (by omega)
    by_cases hp1 : p = 1
    · simp only [hp1, ite_true]
      rw [hp1] at hcur hr
      rw [hcur, hr]
    · simp only [hp1, ite_false]
      have hl := rh_rightTape_append clock seed bit t (p - 1) (by omega) (by omega)
      rw [hl, hcur, hr]

private theorem drivenWestTrace_extend_black (clock : Nat → Bool) (h : Nat) (seed : List Bool)
    (bit : Bool) (hlen : seed.length = h) (hblack : clock h = true) :
    drivenWestTrace clock (h + 1) (seed ++ [bit]) =
      drivenWestTrace clock h seed ++ [!(clock (h + 1))] := by
  unfold drivenWestTrace
  rw [List.range_succ, List.map_append]
  have hearlier :
      (List.range h).map (Rule30Realization.ycol (rightTape (seed ++ [bit])) clock) =
        (List.range h).map (Rule30Realization.ycol (rightTape seed) clock) := by
    apply List.map_congr_left
    intro t ht
    have hlt := List.mem_range.mp ht
    unfold Rule30Realization.ycol
    rw [rh_rightTape_append clock seed bit t 1 (by omega) (by omega)]
  rw [hearlier]
  simp only [List.map_cons, List.map_nil, Rule30Realization.ycol, hblack, Bool.true_or]
  cases clock (h + 1) <;> rfl

private theorem flatMap_congr_mem {xs : List α} {f g : α → List β}
    (hsame : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons]
    rw [hsame x (by simp), ih (fun y hy => hsame y (by simp [hy]))]

private theorem count_flatMap_double (traces : List (List Bool)) (trace : List Bool) (b : Bool) :
    (traces.flatMap (fun out => [out ++ [b], out ++ [b]])).count (trace ++ [b]) =
      2 * traces.count trace := by
  induction traces with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.count_append, ih, List.count_cons, List.count_nil,
      beq_iff_eq, List.append_left_inj]
    by_cases hsame : hd = trace <;> simp only [hsame, ite_true, ite_false] <;> omega

/-- Across a black clock tick `clock h = true`, extending the finite driven eastern tape model
from horizon `h` to `h + 1` duplicates every trace with the forced suffix `!(clock (h + 1))`,
exactly doubles every fiber multiplicity over `trace ++ [!(clock (h + 1))]`, and identifies
the horizon-`(h + 1)` image with the horizon-`h` image suffixed by `!(clock (h + 1))`. -/
theorem black_tick_fiber_doubling_and_image (clock : Nat → Bool) (h : Nat)
    (hblack : clock h = true) :
    drivenObserved clock (h + 1) = (drivenObserved clock h).flatMap
      (fun trace => [trace ++ [!(clock (h + 1))], trace ++ [!(clock (h + 1))]]) ∧
    (∀ trace : List Bool,
      (drivenObserved clock (h + 1)).count (trace ++ [!(clock (h + 1))]) =
        2 * (drivenObserved clock h).count trace) ∧
    (∀ full : List Bool,
      full ∈ drivenObserved clock (h + 1) ↔
        ∃ trace ∈ drivenObserved clock h, full = trace ++ [!(clock (h + 1))]) := by
  have hdoub : drivenObserved clock (h + 1) = (drivenObserved clock h).flatMap
      (fun trace => [trace ++ [!(clock (h + 1))], trace ++ [!(clock (h + 1))]]) := by
    unfold drivenObserved
    rw [eastTapes, List.map_flatMap, List.flatMap_map]
    apply flatMap_congr_mem
    intro seed hmem
    have hlen := tape_length_of_mem hmem
    simp only [List.map_cons, List.map_nil,
      drivenWestTrace_extend_black clock h seed false hlen hblack,
      drivenWestTrace_extend_black clock h seed true hlen hblack]
  refine ⟨hdoub, ?_, ?_⟩
  · intro trace
    rw [hdoub, count_flatMap_double]
  · intro full
    rw [hdoub, List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self]

/-! ### Metallic-ratio trace cover for periodic odd-black blocks -/

/-- Periodic center clock repeating `a` white ticks followed by `2 * m + 1` black ticks. -/
def oddBlackClock (a m : Nat) (t : Nat) : Bool :=
  decide (a ≤ t % (a + 2 * m + 1))

/-- Metallic-ratio counting sequence `u 0 = 1`, `u 1 = a + 1`, and
`u (k + 2) = a * u (k + 1) + u k`. -/
def metallicCount (a : Nat) : Nat → Nat
  | 0 => 1
  | 1 => a + 1
  | k + 2 => a * metallicCount a (k + 1) + metallicCount a k

/-- Western column-`-1` trace over one `0^a 1^(2 * m + 1)` period when column `+1` first turns
black at white tick `j` (for `j < a`) or stays white across all `a` white ticks (`j = a`). -/
def blockTrace (a m j : Nat) : List Bool :=
  (List.range (a + 2 * m + 1)).map fun s =>
    if s < a then
      Bool.xor (oddBlackClock a m (s + 1)) (decide (j ≤ s))
    else
      !(oddBlackClock a m (s + 1))

/-- Explicit finite cover of allowed length-`(k * (a + 2 * m + 1))` western traces under
`oddBlackClock a m`, indexed by whether the initial eastern cell at column `+1` is constrained
to be white (`forcedWhite = true`) or unconstrained (`forcedWhite = false`). -/
def metallicCover (a m : Nat) : Bool → Nat → List (List Bool)
  | _, 0 => [[]]
  | false, k + 1 =>
      (metallicCover a m false k).map (blockTrace a m a ++ ·) ++
        (List.range a).flatMap (fun j =>
          (metallicCover a m true k).map (blockTrace a m j ++ ·))
  | true, k + 1 =>
      (metallicCover a m false k).map (blockTrace a m a ++ ·) ++
        (List.range (a - 1)).flatMap (fun i =>
          (metallicCover a m true k).map (blockTrace a m (i + 1) ++ ·))

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem metallicCover_step_lengths (a m k : Nat) :
    (metallicCover a m false (k + 1)).length =
      (metallicCover a m false k).length + a * (metallicCover a m true k).length ∧
    (metallicCover a m true (k + 1)).length =
      (metallicCover a m false k).length + (a - 1) * (metallicCover a m true k).length := by
  constructor
  · simp only [metallicCover, List.length_append, List.length_map]
    rw [length_flatMap_const (List.range a) _ (metallicCover a m true k).length (fun _ _ => by simp)]
    simp
  · simp only [metallicCover, List.length_append, List.length_map]
    rw [length_flatMap_const (List.range (a - 1)) _ (metallicCover a m true k).length
      (fun _ _ => by simp)]
    simp

private theorem metallicCover_length (a m k : Nat) :
    (metallicCover a m false k).length = metallicCount a k := by
  cases a with
  | zero =>
    have hcov0 : ∀ n, (metallicCover 0 m false n).length = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hstep := (metallicCover_step_lengths 0 m n).1
        rw [hstep, Nat.zero_mul, Nat.add_zero, ih]
    have hmc0 : ∀ n, metallicCount 0 n = 1 ∧ metallicCount 0 (n + 1) = 1 := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        simp [metallicCount, ih.1]
    rw [hcov0 k, (hmc0 k).1]
  | succ a' =>
    have hrec : ∀ n,
        (metallicCover (a' + 1) m false (n + 2)).length =
          (a' + 1) * (metallicCover (a' + 1) m false (n + 1)).length +
            (metallicCover (a' + 1) m false n).length := by
      intro n
      have h1 := metallicCover_step_lengths (a' + 1) m n
      have h2 := (metallicCover_step_lengths (a' + 1) m (n + 1)).1
      have hsub : a' + 1 - 1 = a' := by omega
      rw [hsub] at h1
      rw [h2, h1.2, h1.1]
      have hdist : (a' + 1) * ((metallicCover (a' + 1) m false n).length +
            a' * (metallicCover (a' + 1) m true n).length) =
          (a' + 1) * (metallicCover (a' + 1) m false n).length +
            a' * ((a' + 1) * (metallicCover (a' + 1) m true n).length) := by
        rw [Nat.mul_add]
        congr 1
        rw [← Nat.mul_assoc, Nat.mul_comm (a' + 1) a', Nat.mul_assoc]
      have hdist2 : (a' + 1) * ((metallicCover (a' + 1) m false n).length +
            (a' + 1) * (metallicCover (a' + 1) m true n).length) =
          ((metallicCover (a' + 1) m false n).length +
            (a' + 1) * (metallicCover (a' + 1) m true n).length) +
          a' * (metallicCover (a' + 1) m false n).length +
          a' * ((a' + 1) * (metallicCover (a' + 1) m true n).length) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
      rw [hdist, hdist2]
      have hlin : (a' + 1) * (metallicCover (a' + 1) m false n).length =
          a' * (metallicCover (a' + 1) m false n).length +
            (metallicCover (a' + 1) m false n).length := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hpair : ∀ n,
        (metallicCover (a' + 1) m false n).length = metallicCount (a' + 1) n ∧
        (metallicCover (a' + 1) m false (n + 1)).length = metallicCount (a' + 1) (n + 1) := by
      intro n
      induction n with
      | zero =>
        constructor
        · rfl
        · have h1 := (metallicCover_step_lengths (a' + 1) m 0).1
          simp [metallicCover, metallicCount] at h1 ⊢
          omega
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [hrec n, ih.2, ih.1]
        rfl
    exact (hpair k).1

private def firstHit (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if firstHit f n < n then firstHit f n else if f n then n else n + 1

private theorem firstHit_spec (f : Nat → Bool) :
    ∀ n, firstHit f n ≤ n ∧
      (∀ s < firstHit f n, f s = false) ∧
      (firstHit f n < n → f (firstHit f n) = true)
  | 0 => ⟨Nat.le_refl 0, fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hle, hbefore, hhit⟩ := firstHit_spec f n
    unfold firstHit
    split
    · rename_i hlt
      exact ⟨by omega, hbefore, fun _ => hhit hlt⟩
    · rename_i hge
      have heq : firstHit f n = n := by omega
      rw [heq] at hbefore
      cases hfn : f n
      · simp only [Bool.false_eq_true, ite_false]
        refine ⟨Nat.le_refl _, ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
        intro s hs
        by_cases hsn : s < n
        · exact hbefore s hsn
        · have : s = n := by omega
          simpa [this] using hfn
      · simp only [ite_true]
        exact ⟨by omega, hbefore, fun _ => hfn⟩

private theorem oddBlackClock_period (a m t : Nat) :
    oddBlackClock a m (t + (a + 2 * m + 1)) = oddBlackClock a m t := by
  simp [oddBlackClock, Nat.add_mod_right]

private theorem odd_black_block_trace_and_reset {X : Nat → Int → Bool} (hx : IsR30 X)
    {t0 a m : Nat} {p : Int}
    (hclock : ∀ s < a + 2 * m + 2, X (t0 + s) p = oddBlackClock a m s) :
    let j := firstHit (fun s => X (t0 + s) (p + 1)) a
    j ≤ a ∧
    (X t0 (p + 1) = false → j < a → 1 ≤ j) ∧
    (j < a → X (t0 + (a + 2 * m + 1)) (p + 1) = false) ∧
    (List.range (a + 2 * m + 1)).map (fun s => X (t0 + s) (p - 1)) = blockTrace a m j := by
  let j := firstHit (fun s => X (t0 + s) (p + 1)) a
  obtain ⟨hjle, hjbefore, hjhit⟩ := firstHit_spec (fun s => X (t0 + s) (p + 1)) a
  have hwhite : ∀ s < a, X (t0 + s) p = false := by
    intro s hs
    rw [hclock s (by omega)]
    simp [oddBlackClock, Nat.mod_eq_of_lt (by omega : s < a + 2 * m + 1)]
    omega
  have hblack : ∀ s, a ≤ s → s < a + 2 * m + 1 → X (t0 + s) p = true := by
    intro s hsa hslt
    rw [hclock s (by omega)]
    simp [oddBlackClock, Nat.mod_eq_of_lt hslt, hsa]
  have hafter : ∀ d, j + d ≤ a → j < a → X (t0 + (j + d)) (p + 1) = true := by
    intro d
    induction d with
    | zero => intro _ hlt; simpa using hjhit hlt
    | succ d ih =>
      intro hle hlt
      have hupd := hx (t0 + (j + d)) (p + 1)
      have hstep : X (t0 + (j + (d + 1))) (p + 1) =
          rule (X (t0 + (j + d)) p) (X (t0 + (j + d)) (p + 1)) (X (t0 + (j + d)) (p + 2)) := by
        simpa [show t0 + (j + d) + 1 = t0 + (j + (d + 1)) by omega,
          show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega] using hupd
      simpa [rule, hwhite (j + d) (by omega), ih (by omega) hlt] using hstep
  have hnonzero : X t0 (p + 1) = false → j < a → 1 ≤ j := by
    intro hw0 hlt
    by_cases hj0 : j = 0
    · have htrue : X (t0 + j) (p + 1) = true := hjhit hlt
      rw [hj0, Nat.add_zero] at htrue
      exact absurd (hw0.symm.trans htrue) (by decide)
    · omega
  have hreset : j < a → X (t0 + (a + 2 * m + 1)) (p + 1) = false := by
    intro hlt
    have hja : X (t0 + a) (p + 1) = true := by
      have := hafter (a - j) (by omega) hlt
      rwa [show j + (a - j) = a by omega] at this
    have hblk0 : ∀ s, 0 ≤ s → s < 0 + 2 * m + 1 → X (t0 + a + s) p = true := by
      intro s _ hslt
      have := hblack (a + s) (by omega) (by omega)
      rwa [show t0 + (a + s) = t0 + a + s by omega] at this
    have hr := odd_black_east_reset hx (t0 := t0 + a) (a := 0) (m := m) (p := p)
      (fun _ h => absurd h (Nat.not_lt_zero _)) hblk0 hja
    rwa [show t0 + a + 0 + 2 * m + 1 = t0 + (a + 2 * m + 1) by omega] at hr
  have htrace :
      (List.range (a + 2 * m + 1)).map (fun s => X (t0 + s) (p - 1)) = blockTrace a m j := by
    unfold blockTrace
    apply List.map_congr_left
    intro s hs
    have hslt := List.mem_range.mp hs
    by_cases hsa : s < a
    · simp only [hsa, ite_true]
      have hstep := hx (t0 + s) p
      have hcnext : X (t0 + s + 1) p = oddBlackClock a m (s + 1) := by
        simpa [show t0 + (s + 1) = t0 + s + 1 by omega] using hclock (s + 1) (by omega)
      have heast : X (t0 + s) (p + 1) = decide (j ≤ s) := by
        by_cases hjs : j ≤ s
        · have := hafter (s - j) (by omega) (by omega)
          rw [show j + (s - j) = s by omega] at this
          simp [this, hjs]
        · have := hjbefore s (by omega)
          simp [this, hjs]
      rw [hcnext, hwhite s hsa, heast] at hstep
      cases h1 : X (t0 + s) (p - 1) <;> cases h2 : oddBlackClock a m (s + 1) <;>
        cases h3 : decide (j ≤ s) <;> simp_all [rule]
    · simp only [hsa, ite_false]
      have hlock := black_tick_lock hx (hblack s (by omega) hslt)
      have hcnext : X (t0 + s + 1) p = oddBlackClock a m (s + 1) := by
        simpa [show t0 + (s + 1) = t0 + s + 1 by omega] using hclock (s + 1) (by omega)
      rw [hlock, hcnext]
  exact ⟨hjle, hnonzero, hreset, htrace⟩

private theorem odd_black_west_trace_mem_cover_aux {X : Nat → Int → Bool} (hx : IsR30 X)
    (a m : Nat) (p : Int) :
    ∀ (k : Nat) (forcedWhite : Bool) (t0 : Nat),
      (forcedWhite = true → X t0 (p + 1) = false) →
      (∀ t < k * (a + 2 * m + 1) + 1, X (t0 + t) p = oddBlackClock a m t) →
      (List.range (k * (a + 2 * m + 1))).map (fun t => X (t0 + t) (p - 1)) ∈
        metallicCover a m forcedWhite k
  | 0, _, _, _, _ => by simp [metallicCover]
  | k + 1, forcedWhite, t0, hfw, hclock => by
    let P := a + 2 * m + 1
    have hsplit : (k + 1) * P = P + k * P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hmap :
        (List.range ((k + 1) * P)).map (fun t => X (t0 + t) (p - 1)) =
          (List.range P).map (fun s => X (t0 + s) (p - 1)) ++
            (List.range (k * P)).map (fun t => X (t0 + P + t) (p - 1)) := by
      rw [hsplit, List.range_add, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      simp [Function.comp, Nat.add_assoc]
    rw [hmap]
    have hblkClock : ∀ s < a + 2 * m + 2, X (t0 + s) p = oddBlackClock a m s := by
      intro s hs
      have : s < (k + 1) * P + 1 := by
        have hkP : P ≤ (k + 1) * P := by
          rw [hsplit]
          omega
        omega
      exact hclock s this
    obtain ⟨hjle, hnonzero, hreset, htrace⟩ := odd_black_block_trace_and_reset hx hblkClock
    let j := firstHit (fun s => X (t0 + s) (p + 1)) a
    have htailClock : ∀ t < k * P + 1, X (t0 + P + t) p = oddBlackClock a m t := by
      intro t ht
      have hlt : P + t < (k + 1) * P + 1 := by rw [hsplit]; omega
      have hc := hclock (P + t) hlt
      rw [show t0 + (P + t) = t0 + P + t by omega,
        show P + t = t + (a + 2 * m + 1) by omega, oddBlackClock_period] at hc
      exact hc
    change (List.range (a + 2 * m + 1)).map (fun s => X (t0 + s) (p - 1)) ++
      (List.range (k * P)).map (fun t => X (t0 + P + t) (p - 1)) ∈
      metallicCover a m forcedWhite (k + 1)
    rw [htrace]
    change blockTrace a m j ++
      (List.range (k * P)).map (fun t => X (t0 + P + t) (p - 1)) ∈
      metallicCover a m forcedWhite (k + 1)
    by_cases hja : j = a
    · have htail := odd_black_west_trace_mem_cover_aux hx a m p k false (t0 + P)
        (fun h => absurd h (by decide)) htailClock
      rw [hja]
      cases forcedWhite <;>
        exact List.mem_append_left _ (List.mem_map_of_mem htail)
    · have hjlt : j < a := by omega
      have htail := odd_black_west_trace_mem_cover_aux hx a m p k true (t0 + P)
        (fun _ => hreset hjlt) htailClock
      cases forcedWhite with
      | false =>
        refine List.mem_append_right _ ?_
        rw [List.mem_flatMap]
        exact ⟨j, List.mem_range.mpr hjlt, List.mem_map_of_mem htail⟩
      | true =>
        have hj1 : 1 ≤ j := hnonzero (hfw rfl) hjlt
        refine List.mem_append_right _ ?_
        rw [List.mem_flatMap]
        refine ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show j - 1 + 1 = j by omega]
        exact List.mem_map_of_mem htail

/-- For every `a`, `m`, and `k`, the explicit finite cover `metallicCover a m false k` has
exact length `metallicCount a k`, contains the length-`(k * (a + 2 * m + 1))` column-`(p - 1)`
trace of every locally Rule 30 history whose column `p` follows `oddBlackClock a m` for
`k * (a + 2 * m + 1) + 1` ticks from `t0`, and bounds the length of every duplicate-free list
of such realized traces or of `drivenObserved` traces by `metallicCount a k`. -/
theorem odd_black_metallic_trace_cover_and_bound (a m k : Nat) :
    (metallicCover a m false k).length = metallicCount a k ∧
    (∀ {X : Nat → Int → Bool} {t0 : Nat} {p : Int}, IsR30 X →
      (∀ t < k * (a + 2 * m + 1) + 1, X (t0 + t) p = oddBlackClock a m t) →
      (List.range (k * (a + 2 * m + 1))).map (fun t => X (t0 + t) (p - 1)) ∈
        metallicCover a m false k) ∧
    (∀ {L : List (List Bool)}, L.Nodup →
      (∀ w ∈ L, ∃ (X : Nat → Int → Bool) (t0 : Nat) (p : Int), IsR30 X ∧
        (∀ t < k * (a + 2 * m + 1) + 1, X (t0 + t) p = oddBlackClock a m t) ∧
        w = (List.range (k * (a + 2 * m + 1))).map (fun t => X (t0 + t) (p - 1))) →
      L.length ≤ metallicCount a k) ∧
    (∀ {L : List (List Bool)}, L.Nodup →
      (∀ w ∈ L, w ∈ drivenObserved (oddBlackClock a m) (k * (a + 2 * m + 1))) →
      L.length ≤ metallicCount a k) := by
  have hlen : (metallicCover a m false k).length = metallicCount a k :=
    metallicCover_length a m k
  have hmem : ∀ {X : Nat → Int → Bool} {t0 : Nat} {p : Int}, IsR30 X →
      (∀ t < k * (a + 2 * m + 1) + 1, X (t0 + t) p = oddBlackClock a m t) →
      (List.range (k * (a + 2 * m + 1))).map (fun t => X (t0 + t) (p - 1)) ∈
        metallicCover a m false k :=
    fun hx hclock =>
      odd_black_west_trace_mem_cover_aux hx a m _ k false _ (fun h => absurd h (by decide)) hclock
  have hisR30 : ∀ {L : List (List Bool)}, L.Nodup →
      (∀ w ∈ L, ∃ (X : Nat → Int → Bool) (t0 : Nat) (p : Int), IsR30 X ∧
        (∀ t < k * (a + 2 * m + 1) + 1, X (t0 + t) p = oddBlackClock a m t) ∧
        w = (List.range (k * (a + 2 * m + 1))).map (fun t => X (t0 + t) (p - 1))) →
      L.length ≤ metallicCount a k := by
    intro L hnodup hsub
    rw [← hlen]
    apply List.Nodup.length_le_of_subset hnodup
    intro w hw
    obtain ⟨X, t0, p, hx, hclock, rfl⟩ := hsub w hw
    exact hmem hx hclock
  refine ⟨hlen, hmem, hisR30, ?_⟩
  intro L hnodup hsub
  apply hisR30 hnodup
  intro w hw
  obtain ⟨seed, _, rfl⟩ := List.mem_map.mp (hsub w hw)
  refine ⟨evol (conf (rightTape seed) (oddBlackClock a m)), 0, 0, fun _ _ => rfl, ?_, ?_⟩
  · intro t _
    simpa [Nat.zero_add, Rule30Realization.lc] using
      evol_conf (rightTape seed) (oddBlackClock a m) t 0
  · unfold drivenWestTrace
    apply List.map_congr_left
    intro t _
    have hcol := evol_conf (rightTape seed) (oddBlackClock a m) t (-1)
    simpa [Nat.zero_add, Rule30Realization.lc] using hcol.symm

end Ruliology.CellularAutomata.Rule30OddBlackMetallicCapacity
