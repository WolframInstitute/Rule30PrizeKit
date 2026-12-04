module

public import Ruliology.CellularAutomata.Rule30WhitePulse
public import Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding

/-!
# Reset-word white padding exclusions via eastern alternating stripes

If a finite strip word `reset` forces the right neighbor `i + 1` black from every initial strip
of width `width ≥ 1` (`Reset width reset = true`), then a following white hold of length `q ≥ 9k`
generates a `(2k + 1)`-cell eastern alternating stripe that locks the right neighbor into the same
period across every block whenever `|u| + |reset| ≤ 2k + 1` (`no_reset_padding`).

Seven concrete reset words are kernel-checked in `commonResets` (`certified_resets`), giving
immediate exclusions for every prefix `u` and `q ≥ 9 ⌊(|u| + |reset|) / 2⌋` in every column of
every configuration with a leftmost black cell (`no_certified_reset_padding`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CrystalReset

open Rule30Realization Rule30WhitePulse
open Rule30StripCertificates (applyWord colConst allBelow_spec fullSet)
open Rule30FiniteStrips (EventuallyWord enc_encRow encRow enc_applyWord)
open Rule30FiniteBlackRuns (black_stays cone_agree)

def Reset (width : Nat) (word : List Bool) : Bool :=
  colConst width (applyWord width word (fullSet width)) true

/-- A forced black neighbor plus a white hold of `9k` ticks creates
the same `(2k + 1)`-cell eastern stripe at each block boundary. If its
width covers the entire prefix before the next reset, the neighbor
repeats phase by phase, in every configuration with a leftmost black cell. -/
theorem no_reset_padding {x : Int → Bool} {lo : Int}
    (black : x lo = true) (left : ∀ p, p < lo → x p = false) (i : Int)
    (u reset : List Bool) (width k q : Nat) (widthFit : 1 ≤ width)
    (detect : Reset width reset = true) (reach : u.length + reset.length ≤ 2 * k + 1)
    (hold : 9 * k ≤ q) (pos : 0 < u.length + reset.length + q) :
    ¬ EventuallyWord x i ((u ++ reset) ++ List.replicate q false) := by
  rintro ⟨T, clock⟩
  let a := u.length + reset.length
  let P := a + q
  let w := (u ++ reset) ++ List.replicate q false
  have hlen : w.length = P := by simp [w, P, a, Nat.add_assoc]
  have ppos : 0 < P := pos
  change ∀ t, T ≤ t → evol x t i = w.getD ((t - T) % w.length) false at clock
  rw [hlen] at clock
  have per (t : Nat) (ht : T ≤ t) : evol x (t + P) i = evol x t i := by
    rw [clock _ (by omega), clock t ht, show t + P - T = (t - T) + P by omega, Nat.add_mod_right]
  let b := fun m => T + m * P
  have next (m : Nat) : b (m + 1) = b m + P := by simp [b, Nat.succ_mul, Nat.add_assoc]
  have phase (m s : Nat) (hs : s < P) : evol x (b m + s) i = w.getD s false := by
    rw [clock _ (by dsimp [b]; omega)]
    rw [show b m + s - T = s + m * P by dsimp [b]; omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have resetPhase (m j : Nat) (fit : j < reset.length) :
      evol x (b m + u.length + j) i = reset.getD j false := by
    rw [show b m + u.length + j = b m + (u.length + j) by omega, phase m _ (by dsimp [P, a]; omega)]
    simp only [w, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by omega), show u.length + j - u.length = j by omega]
  have white (m j : Nat) (fit : j < q) : evol x (b m + a + j) i = false := by
    rw [show b m + a + j = b m + (a + j) by omega, phase m _ (by dsimp [P]; omega)]
    simp only [w, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [a]), List.length_append,
      show a + j - (u.length + reset.length) = j by dsimp [a]; omega]
    simp [fit]
  have capture (m : Nat) : evol x (b m + a) (i + 1) = true := by
    have enc := enc_encRow (x := x) width (b m + u.length) i
    have full : (fullSet width).testBit (encRow x (b m + u.length) i width) = true := by
      unfold fullSet
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true enc.1
    obtain ⟨v, hv, hit⟩ := enc_applyWord reset _ _ (fullSet width) enc full (resetPhase m)
    have reading := allBelow_spec detect v hv.1
    rw [hit, Bool.not_true, Bool.false_or, beq_iff_eq, hv.2 0 (by omega)] at reading
    simpa [a, Nat.add_assoc] using reading
  have late (m j : Nat) (fit : j ≤ q) : evol x (b m + a + j) (i + 1) = true :=
    black_stays x i (b m + a) q (white m) (capture m) j fit
  have stripes (m : Nat) (p : Int) (low : i + 1 ≤ p) (high : p ≤ i + (2 * k + 1 : Nat)) :
      evol x (b (m + 1)) p = stripe i p := by
    rw [next]
    by_cases e : p = i + 1
    · subst p
      simpa [P, stripe, Nat.add_assoc, show i + 1 - i = 1 by omega] using late m q (Nat.le_refl _)
    · have result := shield_stripe x i (b m + a + (q - 9 * k)) k
          (fun j jfit => by
            simpa only [Nat.add_assoc] using late m (q - 9 * k + j) (by omega)) p (by omega) (by omega)
      rwa [show b m + a + (q - 9 * k) + 9 * k = b m + P by dsimp [P]; omega] at result
  have agree (m s : Nat) (lateBlock : 2 ≤ m) (fit : s < P) :
      evol x (T + (m + 1) * P + s) (i + 1) = evol x (T + m * P + s) (i + 1) := by
    change evol x (b (m + 1) + s) (i + 1) = evol x (b m + s) (i + 1)
    by_cases early : s < a
    · apply cone_agree x i (b (m + 1)) (b m) (2 * k + 1) _ _ s (i + 1)
        (by omega) (by omega)
      · intro j
        rw [next, show b m + P + j = b m + j + P by omega, per _ (by dsimp [b]; omega)]
      · intro p low high
        have hm := stripes (m - 1) p low high
        rw [show m - 1 + 1 = m by omega] at hm
        rw [stripes m p low high, hm]
    · have hj : s - a ≤ q := by dsimp [P] at fit; omega
      rw [show b (m + 1) + s = b (m + 1) + a + (s - a) by omega,
        show b m + s = b m + a + (s - a) by omega, late _ _ hj, late _ _ hj]
  exact Rule30FiniteConfigs.not_adjacent black left i ⟨T, P, ppos, per⟩
    ⟨T + 2 * P, P, ppos, Rule30ArbitraryWhitePadding.phase_periodic (fun t => evol x t (i + 1)) T P ppos
      (fun m hm s hs => agree m s hm hs)⟩

def commonResets : List (Nat × List Bool) :=
  [(6, [false, true, true] ++ List.replicate 4 false),
   (6, [false, false, true, true] ++ List.replicate 4 false),
   (6, List.replicate 8 true ++ [false]),
   (6, [false, false] ++ List.replicate 6 true ++ List.replicate 4 false),
   (8, List.replicate 10 false ++ [true] ++ List.replicate 6 false),
   (6, [true, true, true, false, false, true, false, false, false]),
   (6, [true, true, true, true, false, true, true, false, false])]

private theorem common_checked :
    commonResets.all (fun pair => Reset pair.1 pair.2 &&
      decide (1 ≤ pair.1) && decide (0 < pair.2.length)) = true := by
  decide +kernel

theorem certified_resets {width : Nat} {reset : List Bool} (h : (width, reset) ∈ commonResets) :
    (Reset width reset = true ∧ 1 ≤ width) ∧ 0 < reset.length := by
  have entry := List.all_eq_true.mp common_checked (width, reset) h
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using entry

theorem no_certified_reset_padding {x : Int → Bool} {lo : Int}
    (black : x lo = true) (left : ∀ p, p < lo → x p = false) (i : Int)
    (u reset : List Bool) (width q : Nat) (h : (width, reset) ∈ commonResets)
    (hold : 9 * ((u.length + reset.length) / 2) ≤ q) :
    ¬ EventuallyWord x i ((u ++ reset) ++ List.replicate q false) := by
  obtain ⟨⟨detect, fit⟩, pos⟩ := certified_resets h
  exact no_reset_padding black left i u reset width ((u.length + reset.length) / 2) q
    fit detect (by omega) hold (by omega)

end Ruliology.CellularAutomata.Rule30CrystalReset
