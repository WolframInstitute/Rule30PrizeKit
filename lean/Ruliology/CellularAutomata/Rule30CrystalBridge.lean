module

public import Ruliology.CellularAutomata.Rule30WhitePulse
public import Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding

/-!
# Crystal-bridge gap transfer and uniform two-pulse black-shield exclusion

A shared physical eastern alternating stripe of width `w ≥ 2d + 2` determines the entire right
neighbor `i + 1` during a pulse of length `d` and an arbitrary following white gap `0^Z`; whenever
`Z ≥ d + 1 + 9m`, the gap regenerates a `(2m + 1)`-cell white-driven stripe for the next pulse
(`cross_gap`).

Combining the short-gap cone argument with the long-gap crystal regeneration gives one explicit
linear black-run length `B ≥ 9 * shieldSize |u| |v|` that excludes `((u ++ 1^B) ++ v) ++ 0^Z` for
every white-gap length `Z ≥ 0` simultaneously, in every column of every configuration with a
leftmost black cell (`two_crystal_bridge`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CrystalBridge

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30WhitePulse (stripe shield_stripe evol_stripe)
open Rule30FiniteBlackRuns (cone_agree black_stays)
open Rule30FiniteStrips (EventuallyWord)

def HasStripe (x : Int → Bool) (t : Nat) (i origin : Int) (w : Nat) : Prop :=
  ∀ p : Int, i + 1 ≤ p → p ≤ i + w → evol x t p = stripe origin p

private theorem white_zero_cone {x : Int → Bool} {i : Int} (a D : Nat)
    (clock : ∀ s, s < D → evol x (a + s) i = false) :
    ∀ n : Nat, (∀ j, j < n + 1 → evol x (a + D) (i + (j : Int) + 1) = false) →
      ∀ j, j < n + D + 1 → evol x a (i + (j : Int) + 1) = false := by
  induction D generalizing a with
  | zero =>
    intro n hz j hj
    simpa using hz j (by omega)
  | succ D ih =>
    intro n hz
    have hstep : ∀ j, j < (n + 1) + 1 → evol x (a + D) (i + (j : Int) + 1) = false := by
      intro j hj
      induction j using Nat.strongRecOn with
      | ind j ihj =>
        cases j with
        | zero =>
          have h0 : evol x (a + (D + 1)) (i + 1) = false := by simpa using hz 0 (by omega)
          have hclk := clock D (by omega)
          have he : evol x (a + (D + 1)) (i + 1) =
              rule (evol x (a + D) i) (evol x (a + D) (i + 1)) (evol x (a + D) (i + 2)) := by
            rw [show a + (D + 1) = a + D + 1 by omega]
            change rule (evol x (a + D) (i + 1 - 1)) (evol x (a + D) (i + 1)) (evol x (a + D) (i + 1 + 1)) = _
            rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
          rw [he, hclk] at h0
          simpa using (Bool.or_eq_false_iff.mp (by simpa [rule] using h0)).1
        | succ k =>
          have hk := hz k (by omega)
          have he : evol x (a + (D + 1)) (i + (k : Int) + 1) =
              rule (evol x (a + D) (i + (k : Int))) (evol x (a + D) (i + (k : Int) + 1))
                (evol x (a + D) (i + ((k + 1 : Nat) : Int) + 1)) := by
            rw [show a + (D + 1) = a + D + 1 by omega]
            change rule (evol x (a + D) (i + (k : Int) + 1 - 1)) (evol x (a + D) (i + (k : Int) + 1))
              (evol x (a + D) (i + (k : Int) + 1 + 1)) = _
            rw [show i + (k : Int) + 1 - 1 = i + (k : Int) by omega,
              show i + (k : Int) + 1 + 1 = i + ((k + 1 : Nat) : Int) + 1 by omega]
          have hleft : evol x (a + D) (i + (k : Int)) = false := by
            cases k with
            | zero => simpa using clock D (by omega)
            | succ m =>
              rw [show i + ((m + 1 : Nat) : Int) = i + (m : Int) + 1 by omega]
              exact ihj m (by omega) (by omega)
          rw [he, hleft] at hk
          exact (Bool.or_eq_false_iff.mp (by simpa [rule] using hk)).2
    have hprev := ih a (fun s hs => clock s (by omega)) (n + 1) hstep
    intro j hj
    exact hprev j (by omega)

private theorem capture {x : Int → Bool} {i : Int} (a D : Nat)
    (clock : ∀ s, s < D → evol x (a + s) i = false)
    (near : ∃ p : Int, i + 1 ≤ p ∧ p ≤ i + (D + 1 : Nat) ∧ evol x a p = true) :
    evol x (a + D) (i + 1) = true := by
  cases h : evol x (a + D) (i + 1)
  · obtain ⟨p, lo, hi, black⟩ := near
    have hz : ∀ j : Nat, j < 0 + 1 → evol x (a + D) (i + (j : Int) + 1) = false := by
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using h
    let j := (p - i - 1).toNat
    have hj : j < 0 + D + 1 := by dsimp [j]; omega
    have clear := white_zero_cone a D clock 0 hz j hj
    have coord : i + (j : Int) + 1 = p := by dsimp [j]; omega
    rw [coord, black] at clear
    contradiction
  · rfl

private theorem update_agrees {x y : Int → Bool} (A B : Nat) (lo hi : Int)
    (initial : ∀ p, lo ≤ p → p ≤ hi → evol x A p = evol y B p) :
    ∀ s : Nat, ∀ p : Int, lo + s ≤ p → p + s ≤ hi → evol x (A + s) p = evol y (B + s) p := by
  intro s
  induction s with
  | zero => intro p h0 h1; simpa using initial p (by omega) (by omega)
  | succ s ih =>
    intro p h0 h1
    rw [show A + (s + 1) = A + s + 1 by omega, show B + (s + 1) = B + s + 1 by omega]
    change rule (evol x (A + s) (p - 1)) (evol x (A + s) p) (evol x (A + s) (p + 1)) =
      rule (evol y (B + s) (p - 1)) (evol y (B + s) p) (evol y (B + s) (p + 1))
    rw [ih (p - 1) (by omega) (by omega), ih p (by omega) (by omega), ih (p + 1) (by omega) (by omega)]

private theorem near_from_stripe {x : Int → Bool} {i origin : Int} {w : Nat} (T d : Nat)
    (wide : 2 * d + 2 ≤ w) (initial : HasStripe x T i origin w) :
    ∃ p : Int, i + 1 ≤ p ∧ p ≤ i + (d + 2 : Nat) ∧ evol x (T + d) p = true := by
  let p := i + (d + 1 : Nat)
  have dark : stripe origin p = true ∨ stripe origin (p + 1) = true := by
    by_cases odd : (p - origin) % 2 = 1
    · exact Or.inl (decide_eq_true odd)
    · exact Or.inr (decide_eq_true (by omega : (p + 1 - origin) % 2 = 1))
  have hrow (q : Int) (lo : i + 1 ≤ q) (hi : q ≤ i + w) :
      evol x T q = evol (stripe origin) 0 q := initial q lo hi
  have eq (q : Int) (lo : p ≤ q) (hi : q ≤ p + 1) :
      evol x (T + d) q = stripe origin q := by
    have e := update_agrees (x := x) (y := stripe origin) T 0 (i + 1) (i + w) hrow d q
      (by dsimp [p] at *; omega) (by dsimp [p] at *; omega)
    simpa only [Nat.zero_add, evol_stripe] using e
  rcases dark with first | second
  · exact ⟨p, by dsimp [p]; omega, by dsimp [p]; omega, (eq p (by omega) (by omega)).trans first⟩
  · exact ⟨p + 1, by dsimp [p]; omega, by dsimp [p]; omega, (eq (p + 1) (by omega) (by omega)).trans second⟩

private theorem persists {x : Int → Bool} {i : Int} (T d Z : Nat)
    (white : ∀ s, s < Z → evol x (T + d + s) i = false)
    (head : evol x (T + d + (d + 1)) (i + 1) = true)
    (s : Nat) (low : d + 1 ≤ s) (high : s ≤ Z) :
    evol x (T + d + s) (i + 1) = true := by
  have h := black_stays x i (T + d + (d + 1)) (Z - (d + 1))
    (fun j hj => by
      rw [show T + d + (d + 1) + j = T + d + (d + 1 + j) by omega]
      exact white _ (by omega)) head (s - (d + 1)) (by omega)
  rwa [show T + d + (d + 1) + (s - (d + 1)) = T + d + s by omega] at h

private theorem recovered_stripe {x : Int → Bool} {i : Int} (T d Z m : Nat)
    (enough : d + 1 + 9 * m ≤ Z)
    (head : ∀ s, d + 1 ≤ s → s ≤ Z → evol x (T + d + s) (i + 1) = true) :
    HasStripe x (T + d + Z) i i (2 * m + 1) := by
  intro p lo hi
  by_cases first : p = i + 1
  · subst p
    rw [head Z (by omega) (by omega)]
    exact (decide_eq_true (by omega : (i + 1 - i) % 2 = 1)).symm
  · let c := T + d + (Z - 9 * m)
    have black (s : Nat) (fit : s < 9 * m) : evol x (c + s) (i + 1) = true := by
      rw [show c + s = T + d + (Z - 9 * m + s) by dsimp [c]; omega]
      exact head _ (by omega) (by omega)
    have eq := shield_stripe x i c m black p (by omega) (by omega)
    rwa [show c + 9 * m = T + d + Z by dsimp [c]; omega] at eq

/-- A shared physical stripe determines the entire head during a
pulse and the following white gap. A sufficiently long gap also
regenerates the white-driven stripe for the next pulse. -/
theorem cross_gap {x : Int → Bool} {i origin : Int} (T U w d Z : Nat)
    (wide : 2 * d + 2 ≤ w)
    (left : HasStripe x T i origin w) (right : HasStripe x U i origin w)
    (driver : ∀ s, evol x (T + s) i = evol x (U + s) i)
    (white : ∀ s, s < Z → evol x (T + d + s) i = false) :
    (∀ s, s ≤ d + Z → evol x (T + s) (i + 1) = evol x (U + s) (i + 1)) ∧
    ∀ m, d + 1 + 9 * m ≤ Z →
      HasStripe x (T + d + Z) i i (2 * m + 1) ∧ HasStripe x (U + d + Z) i i (2 * m + 1) := by
  have other (s : Nat) (fit : s < Z) : evol x (U + d + s) i = false := by
    rw [show U + d + s = U + (d + s) by omega, ← driver (d + s), ← Nat.add_assoc]
    exact white s fit
  have compare (s : Nat) (early : s + 1 ≤ w) : evol x (T + s) (i + 1) = evol x (U + s) (i + 1) :=
    cone_agree x i T U w driver (fun p lo hi => (left p lo hi).trans (right p lo hi).symm)
      s (i + 1) (by omega) (by omega)
  have startT (fit : d + 1 ≤ Z) : evol x (T + d + (d + 1)) (i + 1) = true :=
    capture (T + d) (d + 1) (fun s hs => white s (by omega)) (near_from_stripe T d wide left)
  have startU (fit : d + 1 ≤ Z) : evol x (U + d + (d + 1)) (i + 1) = true :=
    capture (U + d) (d + 1) (fun s hs => other s (by omega)) (near_from_stripe U d wide right)
  refine ⟨?_, ?_⟩
  · intro s fit
    by_cases early : s + 1 ≤ w
    · exact compare s early
    · rw [show T + s = T + d + (s - d) by omega, show U + s = U + d + (s - d) by omega]
      rw [persists T d Z white (startT (by omega)) (s - d) (by omega) (by omega),
        persists U d Z other (startU (by omega)) (s - d) (by omega) (by omega)]
  · intro m enough
    exact ⟨recovered_stripe T d Z m enough (persists T d Z white (startT (by omega))),
      recovered_stripe U d Z m enough (persists U d Z other (startU (by omega)))⟩

private theorem rotate_word {x : Int → Bool} {i : Int} (a b : List Bool) :
    EventuallyWord x i (a ++ b) → EventuallyWord x i (b ++ a) := by
  rintro ⟨t, tail⟩
  refine ⟨t + a.length, ?_⟩
  intro s hs
  have v := tail s (by omega)
  let p := a.length + b.length
  rw [List.length_append] at v ⊢
  rw [Nat.add_comm b.length a.length]
  let j := (s - (t + a.length)) % p
  have tick : s - t = (s - (t + a.length)) + a.length := by omega
  have phase : (s - t) % p = (j + a.length) % p := by
    rw [tick]
    exact (Nat.add_mod _ a.length p).trans (by rw [Nat.add_mod j a.length p]; simp [j])
  have pp : p = 0 ∨ 0 < p := by omega
  change evol x s i = (b ++ a).getD j false
  rw [v, phase]
  rcases pp with hz | hp
  · have hb : b = [] := List.length_eq_zero_iff.mp (by dsimp [p] at hz; omega)
    have ha : a = [] := List.length_eq_zero_iff.mp (by dsimp [p] at hz; omega)
    simp [ha, hb]
  have hj : j < p := Nat.mod_lt _ hp
  simp only [List.getD_eq_getElem?_getD]
  by_cases low : j < b.length
  · rw [Nat.mod_eq_of_lt (show j + a.length < p by dsimp [p]; omega),
      List.getElem?_append_right (by omega), List.getElem?_append_left low,
      show j + a.length - a.length = j by omega]
  · rw [show j + a.length = (j - b.length) + p by dsimp [p]; omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), List.getElem?_append_left (by dsimp [p] at hj; omega),
      List.getElem?_append_right (by omega)]

private theorem extra_tick {x : Int → Bool} (i : Int) (T U width : Nat) (wide : 2 ≤ width)
    (driver : ∀ s, evol x (T + s) i = evol x (U + s) i)
    (shared : ∀ p : Int, i + 1 ≤ p → p ≤ i + width → evol x T p = evol x U p)
    (last : evol x T (i + width) = true) :
    ∀ s, s ≤ width → evol x (T + s) (i + 1) = evol x (U + s) (i + 1) := by
  have extended (p : Int) (lo : i + 1 ≤ p) (hi : p ≤ i + width) :
      evol x (T + 1) p = evol x (U + 1) p := by
    by_cases edge : p = i + width
    · subst p
      have other := (shared (i + width) (by omega) (by omega)).symm.trans last
      change rule (evol x T (i + width - 1)) (evol x T (i + width)) (evol x T (i + width + 1)) =
        rule (evol x U (i + width - 1)) (evol x U (i + width)) (evol x U (i + width + 1))
      rw [last, other, shared _ (by omega) (by omega)]
      rfl
    · exact cone_agree x i T U width driver shared 1 p lo (by omega)
  intro s fit
  cases s with
  | zero => simpa using shared (i + 1) (by omega) (by omega)
  | succ s =>
    have step := cone_agree x i (T + 1) (U + 1) width
      (fun k => by simpa only [Nat.add_assoc] using driver (1 + k)) extended s (i + 1)
        (by omega) (by omega)
    simpa only [Nat.add_assoc, show 1 + s = s + 1 by omega] using step

abbrev whites (n : Nat) := List.replicate n false
abbrev blacks (n : Nat) := List.replicate n true

def splitGap (u v : Nat) : Nat := v + 1 + 9 * ((u + 1) / 2)

def shieldSize (u v : Nat) : Nat :=
  (max (2 * v + 2) (v + splitGap u v - 1 + u) + 1) / 2

/-- The same linear black length excludes this periodic word for every
length of its one white gap. -/
theorem two_crystal_bridge {x : Int → Bool} {lo : Int}
    (hit : x lo = true) (vacuum : ∀ p, p < lo → x p = false) (i : Int)
    (u v : List Bool) (B Z : Nat) (long : 9 * shieldSize u.length v.length ≤ B) :
    ¬ EventuallyWord x i (((u ++ blacks B) ++ v) ++ whites Z) := by
  intro original
  let w := ((blacks B ++ v) ++ whites Z) ++ u
  have rotates : EventuallyWord x i w := by
    have source : EventuallyWord x i (u ++ ((blacks B ++ v) ++ whites Z)) := by
      simpa only [List.append_assoc] using original
    exact rotate_word u _ source
  obtain ⟨T, clock⟩ := rotates
  let k := shieldSize u.length v.length
  let m := (u.length + 1) / 2
  let d := v.length
  let P := B + d + Z + u.length
  let b := fun n => T + n * P
  let e := fun n => b n + B
  have length : w.length = P := by simp [w, P, d, Nat.add_assoc]
  have wide : 2 * d + 2 ≤ 2 * k := by
    have := Nat.le_max_left (2 * d + 2) (d + splitGap u.length d - 1 + u.length)
    dsimp [k, shieldSize, d] at *; omega
  have enough : d + splitGap u.length d - 1 + u.length ≤ 2 * k := by
    have := Nat.le_max_right (2 * d + 2) (d + splitGap u.length d - 1 + u.length)
    dsimp [k, shieldSize, d] at *; omega
  have pos : 0 < P := by dsimp [P]; change 9 * k ≤ B at long; omega
  change ∀ t, T ≤ t → evol x t i = w.getD ((t - T) % w.length) false at clock
  rw [length] at clock
  have periodic (t : Nat) (late : T ≤ t) : evol x (t + P) i = evol x t i := by
    rw [clock _ (by omega), clock t late, show t + P - T = (t - T) + P by omega, Nat.add_mod_right]
  have next (n : Nat) : b (n + 1) = b n + P := by simp [b, Nat.succ_mul, Nat.add_assoc]
  have phase (n s : Nat) (fit : s < P) : evol x (b n + s) i = w.getD s false := by
    rw [clock _ (by dsimp [b]; omega), show b n + s - T = s + n * P by dsimp [b]; omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt fit]
  have blk (n s : Nat) (fit : s < B) : evol x (b n + s) i = true := by
    rw [phase n s (by dsimp [P]; omega)]
    simp [w, List.getD_eq_getElem?_getD, List.getElem?_append_left, fit]
  have wht (n s : Nat) (fit : s < Z) : evol x (e n + d + s) i = false := by
    rw [show e n + d + s = b n + (B + d + s) by dsimp [e]; omega, phase n _ (by dsimp [P]; omega)]
    simp only [w, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show B + d + s < ((blacks B ++ v) ++ whites Z).length by
        simp [d] at *; omega),
      List.getElem?_append_right (show (blacks B ++ v).length ≤ B + d + s by simp [d]),
      List.length_append, List.length_replicate, show B + d + s - (B + v.length) = s by dsimp [d]; omega]
    simp [fit]
  have afterBlack (n : Nat) : HasStripe x (e n) i (i - 1) (2 * k) := by
    let start := b n + (B - 9 * k)
    have hold (s : Nat) (fit : s < 9 * k) : evol x (start + s) (i - 1 + 1) = true := by
      rw [show i - 1 + 1 = i by omega, show start + s = b n + (B - 9 * k + s) by dsimp [start]; omega]
      exact blk n _ (by change 9 * k ≤ B at long; omega)
    intro p low high
    have eq := shield_stripe x (i - 1) start k hold p (by omega) (by omega)
    rwa [show start + 9 * k = e n by dsimp [start, e]; change 9 * k ≤ B at long; omega] at eq
  have compare (n s : Nat) : evol x (e (n + 1) + s) i = evol x (e n + s) i := by
    rw [show e (n + 1) + s = e n + s + P by dsimp [e]; rw [next]; omega]
    exact periodic _ (by dsimp [e, b]; omega)
  have remaining (n s : Nat) (fit : s ≤ d + Z + u.length) :
      evol x (e (n + 1) + s) (i + 1) = evol x (e n + s) (i + 1) := by
    by_cases short : Z < splitGap u.length d
    · have eq (p : Int) (low : i + 1 ≤ p) (high : p ≤ i + (2 * k : Nat)) :
          evol x (e (n + 1)) p = evol x (e n) p :=
        (afterBlack (n + 1) p low high).trans (afterBlack n p low high).symm
      have tip : evol x (e (n + 1)) (i + 2 * k) = true := by
        rw [afterBlack (n + 1) _ (by omega) (by omega)]
        exact decide_eq_true (by omega : (i + 2 * (k : Int) - (i - 1)) % 2 = 1)
      exact extra_tick i (e (n + 1)) (e n) (2 * k) (by omega)
        (compare n) eq tip s (by omega)
    · have whiteAhead (j : Nat) (hj : j < Z) :
          evol x (e (n + 1) + d + j) i = false := wht (n + 1) j hj
      have gate := cross_gap (e (n + 1)) (e n) (2 * k) d Z wide
        (afterBlack (n + 1)) (afterBlack n) (compare n) whiteAhead
      by_cases early : s ≤ d + Z
      · exact gate.1 s early
      · obtain ⟨a, c⟩ := gate.2 m (by dsimp [m, splitGap] at *; omega)
        let j := s - (d + Z)
        have samedrive (q : Nat) :
            evol x (e (n + 1) + d + Z + q) i = evol x (e n + d + Z + q) i := by
          simpa only [Nat.add_assoc] using compare n ((d + Z) + q)
        have tailEq := cone_agree x i (e (n + 1) + d + Z) (e n + d + Z) (2 * m + 1)
          samedrive (fun p low high => (a p low high).trans (c p low high).symm)
          j (i + 1) (by omega) (by dsimp [m, j]; omega)
        rwa [show e (n + 1) + d + Z + j = e (n + 1) + s by dsimp [j]; omega,
          show e n + d + Z + j = e n + s by dsimp [j]; omega] at tailEq
  have field (n s : Nat) (_ : 2 ≤ n) (fit : s < P) :
      Rule30FiniteMaskedJen.orCol x i (T + (n + 1) * P + s) =
        Rule30FiniteMaskedJen.orCol x i (T + n * P + s) := by
    change Rule30FiniteMaskedJen.orCol x i (b (n + 1) + s) =
      Rule30FiniteMaskedJen.orCol x i (b n + s)
    unfold Rule30FiniteMaskedJen.orCol
    by_cases early : s < B
    · simp only [blk (n + 1) s early, blk n s early, Bool.true_or]
    · rw [show b (n + 1) + s = e (n + 1) + (s - B) by dsimp [e]; omega,
        show b n + s = e n + (s - B) by dsimp [e]; omega,
        compare n (s - B), remaining n (s - B) (by dsimp [P] at fit; omega)]
  exact Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hit vacuum i ⟨T, P, pos, periodic⟩
    ⟨T + 2 * P, P, pos, Rule30ArbitraryWhitePadding.phase_periodic
      (Rule30FiniteMaskedJen.orCol x i) T P pos (fun n hn s hs => field n s hn hs)⟩

end Ruliology.CellularAutomata.Rule30CrystalBridge
