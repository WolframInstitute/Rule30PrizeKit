module

public import Ruliology.CellularAutomata.Rule30DelayedFolds

/-!
# A repeating column allows no unbalanced relation

Let column `i` of a configuration with a leftmost black cell be eventually periodic. Then for no `s`
is the cell at `i + s + 1`, from some tick on, a function of the cells `i - s, …, i + s` and of the
tick modulo some `q` (`no_unbalanced`). More is true: for every clock there are late ticks of equal
phase with equal cells `i - n, …, i + n` and different cells `i + n` one tick later (`crossing`).
So the XOR of the cell at `i + b` with any function `g` of the cells nearer to `i` is not eventually
periodic (`xor_not_periodic`). With `g` the cell at `p`
this is a pair of cells at different distances (`pair_not_periodic`); with `g` an XOR of cells it is
any mask that reaches further to the right of `i` than to the left.

**Proof.** `crossing` and `xor_not_periodic` are the cases of one column and one row of `Rule30DelayedFolds.crossing` and
`Rule30DelayedFolds.nested_not_periodic`. At the two ticks of `crossing` the cells at `i + s + 1` must differ, which gives
`no_unbalanced`.

The argument uses left permutivity and the leftmost black cell only, so it does not separate Rule 30
from rules such as Rule 90 whose center repeats. In `Rule30Orbit.Endpoint.split` the repeating column
is the right end of the strip and the undecided cell the left end; here the repeating column is in
the middle. `Rule30BondAndMaskAperiodicity.non_nested_f2_mask_jen` treats two XOR masks of which
neither spans the other; here the mask spans the repeating column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30UnbalancedMirror

open Rule30Jen Rule30Realization Rule30FiniteConfigs

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **Crossings.** Beside an eventually periodic column and for every clock `q` there are late ticks of equal phase with equal cells
`i - n, …, i + n` and different cells `i + n` one tick later. -/
theorem crossing (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (n : Nat) (hn : 1 ≤ n) (T q : Nat) (hq : 0 < q) :
    ∃ u v, T ≤ u ∧ T ≤ v ∧ u % q = v % q ∧ (∀ p, i - n ≤ p → p ≤ i + n → evol x u p = evol x v p) ∧
      evol x (u + 1) (i + n) ≠ evol x (v + 1) (i + n) := by
  obtain ⟨u, v, hu, hv, m, e, d⟩ := Rule30DelayedFolds.crossing hlo hzero (Int.le_refl i) (f := fun _ => false) (fun _ _ _ => rfl)
    (by simpa using hc) (r := i + n) (by omega) 0 T q hq
  exact ⟨u, v, hu, hv, m, fun p h1 h2 => e 0 p h2 (by omega) (by omega), d⟩

/-- **No unbalanced relation.** If column `i` is eventually periodic, the cell at `i + s + 1` is
never decided, from some tick on, by the cells `i - s, …, i + s` and the tick modulo `q`. -/
theorem no_unbalanced (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (s : Nat) :
    ¬ ∃ T q : Nat, 0 < q ∧ ∀ u v, T ≤ u → T ≤ v → u % q = v % q →
      (∀ p, i - s ≤ p → p ≤ i + s → evol x u p = evol x v p) →
      evol x u (i + s + 1) = evol x v (i + s + 1) := by
  rintro ⟨T, q, hq, hf⟩
  by_cases hs : s = 0
  · subst hs
    obtain ⟨S, P, hP, per⟩ := id hc
    refine not_adjacent hlo hzero i hc ⟨max S T, q * P, Nat.mul_pos hq hP, fun t ht => ?_⟩
    have c := periodic_mul (f := fun t => evol x t i) per q t (by omega)
    have := hf (t + q * P) t (by omega) (by omega) (Nat.add_mul_mod_self_left t q P) fun p h1 h2 => by
      obtain rfl : p = i := by omega
      exact c
    simpa using this
  · obtain ⟨u, v, hu, hv, m, e, d⟩ := crossing hlo hzero i hc s (by omega) T q hq
    refine d ?_
    show rule (evol x u (i + s - 1)) (evol x u (i + s)) (evol x u (i + s + 1)) =
      rule (evol x v (i + s - 1)) (evol x v (i + s)) (evol x v (i + s + 1))
    rw [e _ (by omega) (by omega), e _ (by omega) (by omega), hf u v hu hv m e]

/-- **No unbalanced XOR.** If column `i` is eventually periodic and `g` depends on the cells nearer
to `i` than `i + b` only, the XOR of `g` and the cell at `i + b` is not eventually periodic. -/
theorem xor_not_periodic (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (b : Nat)
    (hb : 1 ≤ b) (g : (Int → Bool) → Bool)
    (hg : ∀ u v : Int → Bool, (∀ p, i - b < p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) :=
  Rule30DelayedFolds.nested_not_periodic hlo hzero (Int.le_refl i) (f := fun _ => false) (fun _ _ _ => rfl) (by simpa using hc)
    (r := i + b) (by omega) (l := i - b + 1) (by omega) g fun y z h => hg y z fun p h1 h2 => h p (by omega) h2

/-- **An unbalanced pair.** If column `i` is eventually periodic and `p` is nearer to `i` than
`i + b` is, the XOR of the cells at `p` and `i + b` is not eventually periodic. -/
theorem pair_not_periodic (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (b : Nat)
    (p : Int) (h1 : i - b < p) (h2 : p < i + b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t p) (evol x t (i + b)) :=
  xor_not_periodic hlo hzero i hc b (by omega) (fun r => r p) fun _ _ h => h p h1 h2

end

/-- The center column of the single black cell: if it is eventually periodic, no pair `-a`, `b`
with `a < b` has an eventually periodic XOR. -/
theorem center_xor_not_periodic (hc : EventuallyPeriodic fun t => cell t 0) (a b : Nat)
    (hab : a < b) : ¬ EventuallyPeriodic fun t => xor (cell t (-(a : Int))) (cell t b) := by
  have h := pair_not_periodic (x := seed) (lo := 0) (by decide)
    (fun p hp => by simp [seed]; omega) 0 (by simpa only [evol_seed] using hc) b (-(a : Int))
    (by omega) (by omega)
  simpa only [evol_seed, Int.zero_add] using h

end Rule30UnbalancedMirror
end Ruliology.CellularAutomata
