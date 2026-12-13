module

public import Ruliology.CellularAutomata.Rule30Orbit.Discrepancy

/-!
# Rule 30 orbit comparisons — Masks

Use `Spectrum.iff_high` to convert hypotheses about eventual periodicity
into agreement tests at every dyadic scale. For a mirror XOR the same
distance must work at every scale. For two masks whose left and right
endpoints both move strictly right, the hypothesis that their traces
cannot both be eventually periodic gives `High` for at least one trace.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Across
open Rule30Jen Rule30Prize Spectrum

/-- If the XOR of the cells at sites `−j` and `j` is not eventually periodic
for some `1 ≤ j ≤ 4`, that same mirror passes the test at every scale. -/
theorem mirror (aperiodic : ∃ j : Nat, 1 ≤ j ∧ j ≤ 4 ∧
    ¬ EventuallyPeriodic (fun t => xor (cell t (-(j:Int))) (cell t j))) : ∃ j : Nat, 1 ≤ j ∧ j ≤ 4 ∧
    High (fun t => xor (cell t (-(j:Int))) (cell t j)) := by
  obtain ⟨j,h,l,p⟩ := aperiodic
  exact ⟨j,h,l,(iff_high _).mp p⟩

/- Assume that masks on [a,b] and [c,d] with a < c and b < d cannot
both have eventually periodic traces, for any choices of taps. The
half-line argument also assumes that a mask on [0,0] reads the center. -/
variable (spanParityDf : Int → Int → (Int → Bool) → Nat → Bool)
    (non_nested : ∀ {a b c d : Int}, a ≤ b → c ≤ d → a < c → b < d →
      ∀ tap tap', ¬ (EventuallyPeriodic (spanParityDf a b tap) ∧
        EventuallyPeriodic (spanParityDf c d tap')))
    (singleton : ∀ tap t, spanParityDf 0 0 tap t = center t)

include non_nested in
theorem separate {a b c d : Int} (ab : a≤b) (cd : c≤d)
    (ac : a<c) (bd : b<d) (tap tap' : Int → Bool) :
    High (spanParityDf a b tap) ∨ High (spanParityDf c d tap') := by
  rw [←iff_high,←iff_high]
  by_cases h : EventuallyPeriodic (spanParityDf a b tap)
  · exact Or.inr fun k => non_nested ab cd ac bd tap tap' ⟨h,k⟩
  exact Or.inl h

include non_nested singleton in
/-- A single failed mask confined to a strict half suffices.
There is no premise about uniformity in the spatial width. -/
theorem half (e : EventuallyPeriodic center) {a b : Int} (s : a≤b)
    (p : b<0 ∨ 0<a) (tap : Int → Bool) : High (spanParityDf a b tap) := by
  have c : ¬High (spanParityDf 0 0 tap) := by
    rw [←iff_high]
    have eq : spanParityDf 0 0 tap=center := funext (singleton tap)
    rw [eq]
    exact fun z => z e
  rcases p with l|l
  · exact (separate spanParityDf non_nested s (Int.le_refl 0) (by omega) l tap tap).resolve_right c
  · exact (separate spanParityDf non_nested (Int.le_refl 0) s l (by omega) tap tap).resolve_left c

include non_nested singleton in
theorem problem1_of_deficient {a b : Int} (s : a≤b)
    (p : b<0 ∨ 0<a) (tap : Int → Bool) (n : ¬High (spanParityDf a b tap)) :
    Problem1 := fun e => n (half spanParityDf non_nested singleton e s p tap)

/-- If no bond trace can be eventually periodic together with the center,
then an eventually periodic center forces every bond trace to pass `High`. -/
theorem bonds (xorBondDf : Int → Nat → Bool)
    (exclusive : ∀ k, ¬ (EventuallyPeriodic center ∧ EventuallyPeriodic (xorBondDf k)))
    (e : EventuallyPeriodic center) (k : Int) :
    High (xorBondDf k) :=
  (iff_high _).mp (fun h =>
    exclusive k ⟨e,h⟩)

end Ruliology.CellularAutomata.Rule30Orbit.Across
