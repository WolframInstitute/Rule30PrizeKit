module

public import Ruliology.CellularAutomata.Rule30AffineFactors
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-!
# Corner screening and `1?100` local-boundary screening for Rule 30

Combines `Rule30AffineFactors.flip_left_diagonal` and `Rule30EvasivenessCertificate.right_corner_indep`
to describe how a single-cell flip beside a black right neighbor propagates along the left light-cone
boundary:

1. `corner_screening`: for any row `x : Int → Bool` with `x (s + 1) = true`, flipping site `s`
   (`x' := flipSite s x`) leaves every cell `y < s - n` unchanged, flips `s - n` if and only if
   every cell `evol x r (s - 1 - r)` for `r < n` is white, leaves `s + 1 - n` unchanged for every
   `n : Nat`, and forces `evol x n (s + 1 - n) = true` whenever the flip reaches `s - n`.
2. `window_1x100_screening`: one-step corollary for two rows differing only at `B - 1` inside the
   five-cell local pattern `1?100` at `B - 2 .. B + 2` (with arbitrary exterior). After one step the
   rows differ only at `B` beside a black cell at `B + 1`, so for all `t ≥ 1` they agree on
   `y ≤ B - t` and at `B + 2 - t`, disagree at `B + 1 - t` iff `evol r0 r (B - r) = false` for all
   `2 ≤ r < t`, force `evol r0 t (B + 2 - t) = true` when that holds, and screen the center cell
   at `t = B + 2` when `B : Nat`.

Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CornerScreening

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30AffineFactors (flipSite flip_left_diagonal)
open Ruliology.CellularAutomata.Rule30EvasivenessCertificate
  (evol_succ_first evol_one right_corner_indep)

/-- If `x (s + 1) = true`, flipping site `s` (`x' = flipSite s x`) leaves
every site `y < s - n` unchanged, flips `s - n` iff the diagonal `s - 1 - r` (`r < n`) is white,
leaves `s + 1 - n` unchanged for every `n : Nat`, and forces `evol x n (s + 1 - n) = true`
whenever that diagonal is white. -/
theorem corner_screening (x : Int → Bool) (s : Int) (hx : x (s + 1) = true) (n : Nat) :
    (∀ y : Int, y < s - (n : Int) → evol (flipSite s x) n y = evol x n y) ∧
    (evol (flipSite s x) n (s - (n : Int)) ≠ evol x n (s - (n : Int)) ↔
      ∀ r : Nat, r < n → evol x r (s - 1 - (r : Int)) = false) ∧
    evol (flipSite s x) n (s + 1 - (n : Int)) = evol x n (s + 1 - (n : Int)) ∧
    ((∀ r : Nat, r < n → evol x r (s - 1 - (r : Int)) = false) →
      evol x n (s + 1 - (n : Int)) = true) := by
  have hdiag := flip_left_diagonal n s x
  have hscr : ∀ m : Nat, evol (flipSite s x) m (s + 1 - (m : Int)) = evol x m (s + 1 - (m : Int)) := by
    intro m
    symm
    apply right_corner_indep m x (flipSite s x) (s + 1 - (m : Int))
    · rw [show s + 1 - (m : Int) + (m : Int) = s + 1 by omega]; exact hx
    · intro q _ _ hq
      have hne : q ≠ s := by omega
      simp [flipSite, hne]
  refine ⟨hdiag.1, hdiag.2, hscr n, ?_⟩
  intro hwhite
  cases n with
  | zero =>
    simpa [evol] using hx
  | succ m =>
    have hL : evol (flipSite s x) m (s - 1 - (m : Int)) = evol x m (s - 1 - (m : Int)) :=
      (flip_left_diagonal m s x).1 (s - 1 - (m : Int)) (by omega)
    have hL0 : evol x m (s - 1 - (m : Int)) = false := hwhite m (Nat.lt_succ_self m)
    have hM : evol (flipSite s x) m (s - (m : Int)) ≠ evol x m (s - (m : Int)) :=
      (flip_left_diagonal m s x).2.mpr (fun r hr => hwhite r (Nat.lt_succ_of_lt hr))
    have hR : evol (flipSite s x) m (s + 1 - (m : Int)) = evol x m (s + 1 - (m : Int)) := hscr m
    have heq : evol (flipSite s x) (m + 1) (s + 1 - ((m + 1 : Nat) : Int)) =
        evol x (m + 1) (s + 1 - ((m + 1 : Nat) : Int)) := hscr (m + 1)
    have hstep : ∀ u : Int → Bool,
        evol u (m + 1) (s + 1 - ((m + 1 : Nat) : Int)) =
        rule (evol u m (s - 1 - (m : Int))) (evol u m (s - (m : Int)))
          (evol u m (s + 1 - (m : Int))) := by
      intro u
      show rule (evol u m (s + 1 - ((m + 1 : Nat) : Int) - 1))
        (evol u m (s + 1 - ((m + 1 : Nat) : Int)))
        (evol u m (s + 1 - ((m + 1 : Nat) : Int) + 1)) = _
      rw [show s + 1 - ((m + 1 : Nat) : Int) - 1 = s - 1 - (m : Int) by omega,
          show s + 1 - ((m + 1 : Nat) : Int) = s - (m : Int) by omega,
          show s - (m : Int) + 1 = s + 1 - (m : Int) by omega]
    rw [hstep x, hstep (flipSite s x), hL, hL0, hR] at heq
    rw [hstep x, hL0]
    cases hm1 : evol (flipSite s x) m (s - (m : Int)) <;>
    cases hm2 : evol x m (s - (m : Int)) <;>
    cases hr : evol x m (s + 1 - (m : Int)) <;>
    simp_all [rule]

/-- One-step `1?100` local-boundary screening corollary: if `r0` has `r0 (B - 2) = true`,
`r0 B = true`, and `r0 (B + 1) = r0 (B + 2) = false` (arbitrary exterior), then flipping `B - 1`
gives `evol (flipSite (B - 1) r0) 1 = flipSite B (evol r0 1)` with `evol r0 1 (B + 1) = true`,
so `corner_screening` applies from `t = 1` onward and screens the center cell at `t = B + 2` for
every `B : Nat`. -/
theorem window_1x100_screening (r0 : Int → Bool) (B : Int)
    (hBm2 : r0 (B - 2) = true) (hB : r0 B = true)
    (hBp1 : r0 (B + 1) = false) (hBp2 : r0 (B + 2) = false) :
    (∀ t : Nat, 1 ≤ t →
      (∀ y : Int, y ≤ B - (t : Int) → evol (flipSite (B - 1) r0) t y = evol r0 t y) ∧
      (evol (flipSite (B - 1) r0) t (B + 1 - (t : Int)) ≠ evol r0 t (B + 1 - (t : Int)) ↔
        ∀ r : Nat, 2 ≤ r → r < t → evol r0 r (B - (r : Int)) = false) ∧
      evol (flipSite (B - 1) r0) t (B + 2 - (t : Int)) = evol r0 t (B + 2 - (t : Int)) ∧
      ((∀ r : Nat, 2 ≤ r → r < t → evol r0 r (B - (r : Int)) = false) →
        evol r0 t (B + 2 - (t : Int)) = true)) ∧
    (∀ n : Nat, (n : Int) = B →
      evol (flipSite (B - 1) r0) (n + 2) 0 = evol r0 (n + 2) 0) := by
  have h1_eq : evol (flipSite (B - 1) r0) 1 = flipSite B (evol r0 1) := by
    funext q
    rw [evol_one]
    by_cases hqB : q = B
    · have hne1 : B ≠ B - 1 := by omega
      have hne2 : B + 1 ≠ B - 1 := by omega
      rw [hqB]
      simp only [flipSite, beq_self_eq_true, ↓reduceIte, evol_one,
        beq_false_of_ne hne1, beq_false_of_ne hne2, hB, hBp1]
      cases r0 (B - 1) <;> rfl
    · simp only [flipSite, beq_false_of_ne hqB, Bool.false_eq_true, ↓reduceIte, evol_one]
      by_cases hqm1 : q = B - 1
      · subst hqm1
        rw [show B - 1 - 1 = B - 2 by omega, show B - 1 + 1 = B by omega]
        simp only [beq_false_of_ne (by omega : B - 2 ≠ B - 1), beq_self_eq_true,
          beq_false_of_ne (by omega : B ≠ B - 1), Bool.false_eq_true, ↓reduceIte, hBm2, hB]
        cases r0 (B - 1) <;> rfl
      · by_cases hqm2 : q = B - 2
        · subst hqm2
          rw [show B - 2 + 1 = B - 1 by omega]
          simp only [beq_false_of_ne (by omega : B - 2 - 1 ≠ B - 1),
            beq_false_of_ne (by omega : B - 2 ≠ B - 1), beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte, hBm2]
          cases r0 (B - 2 - 1) <;> cases r0 (B - 1) <;> rfl
        · simp only [beq_false_of_ne (by omega : q - 1 ≠ B - 1),
            beq_false_of_ne hqm1, beq_false_of_ne (by omega : q + 1 ≠ B - 1),
            Bool.false_eq_true, ↓reduceIte]
  have h1_Bp1 : evol r0 1 (B + 1) = true := by
    rw [evol_one, show B + 1 - 1 = B by omega, show B + 1 + 1 = B + 2 by omega, hB, hBp1, hBp2]
    rfl
  have h1_Bm1 : evol r0 1 (B - 1) = false := by
    rw [evol_one, show B - 1 - 1 = B - 2 by omega, show B - 1 + 1 = B by omega, hBm2, hB]
    cases r0 (B - 1) <;> rfl
  have hmain : ∀ t : Nat, 1 ≤ t →
      (∀ y : Int, y ≤ B - (t : Int) → evol (flipSite (B - 1) r0) t y = evol r0 t y) ∧
      (evol (flipSite (B - 1) r0) t (B + 1 - (t : Int)) ≠ evol r0 t (B + 1 - (t : Int)) ↔
        ∀ r : Nat, 2 ≤ r → r < t → evol r0 r (B - (r : Int)) = false) ∧
      evol (flipSite (B - 1) r0) t (B + 2 - (t : Int)) = evol r0 t (B + 2 - (t : Int)) ∧
      ((∀ r : Nat, 2 ≤ r → r < t → evol r0 r (B - (r : Int)) = false) →
        evol r0 t (B + 2 - (t : Int)) = true) := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have hc := corner_screening (evol r0 1) B h1_Bp1 m
    have hev : ∀ u : Int → Bool, ∀ y : Int, evol u (m + 1) y = evol (evol u 1) m y :=
      fun u y => evol_succ_first u m y
    have hwhite_iff :
        (∀ r : Nat, r < m → evol (evol r0 1) r (B - 1 - (r : Int)) = false) ↔
        (∀ r : Nat, 2 ≤ r → r < m + 1 → evol r0 r (B - (r : Int)) = false) := by
      constructor
      · intro h r hr2 hrt
        have hr' := h (r - 1) (by omega)
        rw [← evol_succ_first r0 (r - 1), show r - 1 + 1 = r by omega,
            show B - 1 - ((r - 1 : Nat) : Int) = B - (r : Int) by omega] at hr'
        exact hr'
      · intro h r hr
        cases r with
        | zero => simpa [evol] using h1_Bm1
        | succ k =>
          have h' := h (k + 2) (by omega) (by omega)
          rw [evol_succ_first r0 (k + 1)] at h'
          rw [show B - 1 - ((k + 1 : Nat) : Int) = B - ((k + 2 : Nat) : Int) by omega]
          exact h'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [hev, hev, h1_eq]
      exact hc.1 y (by omega)
    · rw [hev, hev, h1_eq,
          show B + 1 - ((m + 1 : Nat) : Int) = B - (m : Int) by omega]
      exact hc.2.1.trans hwhite_iff
    · rw [hev, hev, h1_eq,
          show B + 2 - ((m + 1 : Nat) : Int) = B + 1 - (m : Int) by omega]
      exact hc.2.2.1
    · intro h
      rw [hev, show B + 2 - ((m + 1 : Nat) : Int) = B + 1 - (m : Int) by omega]
      exact hc.2.2.2 (hwhite_iff.mpr h)
  refine ⟨hmain, fun n hn => ?_⟩
  have h := (hmain (n + 2) (by omega)).2.2.1
  rw [show B + 2 - ((n + 2 : Nat) : Int) = 0 by omega] at h
  exact h

end Ruliology.CellularAutomata.Rule30CornerScreening
